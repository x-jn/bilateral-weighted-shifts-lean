"""Run the pinned Lake comparator on a clean local Linux snapshot."""
from contextlib import ExitStack
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess as sp
import sys
import tempfile

from audit import LEAN, REGISTRY, check_config, check_deps, require

LEAN_COMMIT = "6be762c4573d467cf3159beda61a8e74cc269a36"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
STEPS = ["resolve_dependencies", "build_challenge", "export_challenge", "build_solution",
         "export_solution", "compare_statements", "check_axioms"]


def unique(pairs):
    obj = {}
    for k, v in pairs:
        require(k not in obj, f"duplicate JSON key {k}")
        obj[k] = v
    return obj


def targets(path):
    obj = json.loads(path.read_bytes(), object_pairs_hook=unique)
    names = obj.get("theorem_names", [])
    require(names == list(REGISTRY), f"wrong theorem list, expected {list(REGISTRY)}, got {names}")
    require(obj == dict(challenge_module="Challenge", solution_module="Solution",
                        theorem_names=names, permitted_axioms=AXIOMS),
            "only the two module names, nineteen targets and three standard axioms are allowed")
    return obj


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def output(*cmd):
    return sp.check_output(cmd, cwd=LEAN, text=True).strip()


def run(*cmd, cwd=LEAN):
    sp.run(cmd, check=True, cwd=cwd, stdout=sys.stderr)


def prepare():
    require(sys.platform == "linux" and os.getuid() != 0 and os.geteuid() != 0,
            "use an unprivileged Linux account")
    require("COMPARATOR_BWRAP" not in os.environ, "use the system bwrap")
    run("unshare", "-Urn", "/bin/true")
    run("bwrap", "--unshare-user", "--unshare-net", "--unshare-pid", "--ro-bind", "/", "/",
        "--proc", "/proc", "--dev", "/dev", "--", "/bin/true")
    deps = check_config()
    require(not (LEAN / ".lake").exists(), "the guest requires a fresh source tree")
    version = output("lean", "--version")
    require("version 4.37.1," in version and LEAN_COMMIT in version, version)
    prefix = Path(output("lean", "--print-prefix")).resolve()
    tools = {}
    for tool in ["lean", "lake", "leanexport", "leanchecker", "con-ron", "nanoda_bin"]:
        exe = prefix / "bin" / tool
        require(exe.is_file() and os.access(exe, os.X_OK), f"missing bundled executable {tool}")
        tools[tool] = digest(exe)
    os.environ["PATH"] = str(prefix / "bin") + os.pathsep + os.environ["PATH"]
    require("--json" in output("lake", "comparator", "--help"), "missing lake comparator")
    print(version, output("lake", "--version"), output("bwrap", "--version"), file=sys.stderr)

    # Fetch only public Git objects from the hash-checked manifest. Never copy
    # a host .lake, a previous project build or authentication into the VM.
    for dep in deps:
        folder = LEAN / ".lake/packages" / dep["name"]
        folder.mkdir(parents=True)
        run("git", "init", "-q", cwd=folder)
        run("git", "remote", "add", "origin", dep["url"], cwd=folder)
        # A remote TLS interruption can occur before any object is written.
        # Fetch the exact pinned public object again, keeping all revision checks.
        for attempt in range(3):
            try:
                run("git", "-c", "credential.helper=", "-c", "http.version=HTTP/1.1",
                    "fetch", "--quiet", "--no-tags", "--depth=1", "origin", dep["rev"], cwd=folder)
                break
            except sp.CalledProcessError as exc:
                if exc.returncode != 128 or attempt == 2:
                    raise
        run("git", "checkout", "-q", "--detach", dep["rev"], cwd=folder)
    check_deps(deps, True)
    require((LEAN / ".lake/packages/mathlib/lean-toolchain").read_bytes()
            == (LEAN / "lean-toolchain").read_bytes(), "Mathlib selects a different Lean")
    run("lake", "exe", "cache", "get")
    check_deps(deps, True)
    return prefix, dict(lean=version, lake=output("lake", "--version"), binaries=tools,
                        bwrap=output("bwrap", "--version"), uid=os.getuid(),
                        platform=platform.platform(), packages={d["name"]: d["rev"] for d in deps})


def inspect_export(stream):
    """Identify theorem records and axiom declarations in the exact temporary export."""
    stream.seek(0)
    meta = json.loads(next(stream))["meta"]
    require(meta["lean"]["githash"] == LEAN_COMMIT and meta["format"]["version"] == "3.1.0", meta)
    names = {0: ""}
    found, axioms = [], set()
    for line in stream:
        if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
            continue
        row = json.loads(line)
        if "in" in row:
            entry = row.get("str", row.get("num"))
            prefix = names[entry["pre"]]
            part = str(entry.get("str", entry.get("i")))
            names[row["in"]] = prefix + "." + part if prefix else part
        elif "axiom" in row:
            axioms.add(names[row["axiom"]["name"]])
        else:
            name = names[row["thm"]["name"]]
            if name.startswith("BWSRegistry."):
                found.append(name)
    require(sorted(found) == sorted(REGISTRY), f"wrong theorem records {found}")
    kind = "Challenge" if "sorryAx" in axioms else "Solution"
    expected = set(AXIOMS) | ({"sorryAx"} if kind == "Challenge" else set())
    require(axioms == expected, f"{kind} export axioms {axioms}")
    stream.seek(0)
    return kind, dict(sha256=hashlib.file_digest(stream, "sha256").hexdigest(),
                      bytes=os.fstat(stream.fileno()).st_size, metadata=meta,
                      theorems=sorted(found), axioms=sorted(axioms))


def observe(process, tmp, stack):
    # Lake 4.37.1 removes both files as soon as the judge returns. Hold
    # read-only descriptors while the real comparator runs, then read them
    # only after it closes its writers. Nothing is injected into any kernel.
    opened = {}
    while process.poll() is None and len(opened) < 2:
        for path in tmp.iterdir():
            if path in opened or path.is_symlink() or not path.is_file():
                continue
            try:
                stream = path.open("rb")
            except FileNotFoundError:
                continue
            if stream.read(8) == b'{"meta":':
                opened[path] = stack.enter_context(stream)
            else:
                stream.close()
        try:
            process.wait(timeout=0.25)
        except sp.TimeoutExpired:
            pass
    return list(opened.values())


def check_judgements(result, config):
    report = result["report"]
    require(result["sandboxed"] is True, "Lake did not use its sandbox")
    require(result["judgement"] == "accepted", result["judgement"])
    require(all(report["config"][k] == v for k, v in config.items())
            and not report["config"].get("definition_names"), "Lake used a different configuration")
    for step in STEPS:
        require(report[step]["judgement"] == "success", f"incomplete step {step}")
    kernels = report["kernel_reports"]
    require(set(kernels) == {"Lean default", "con-ron", "nanoda"}, "missing kernel reports")
    receipt = kernels["con-ron"]["output"]["proc"]
    verdict = (receipt["stdout"] + "\n" + receipt["stderr"]).strip()
    require(re.fullmatch(r"con-ron: accepted [1-9][0-9]* declarations \(--verified\)(?: t=[0-9.]+s)?",
                         verdict), "missing or ambiguous con-ron receipt")
    for name, record in kernels.items():
        require(record["judgement"] == "success", f"{name} did not accept the export")


def judge(prefix):
    config = targets(LEAN / "comparator.json")
    config["external_kernels"] = {name: [str(prefix / "bin" / exe)]
                                  for name, exe in [("nanoda", "nanoda_bin"), ("con-ron", "con-ron")]}
    with tempfile.TemporaryDirectory(prefix="bws-") as scratch, ExitStack() as stack:
        base = Path(scratch)
        tmp = base / "lake"
        tmp.mkdir(mode=0o700)
        cfg = base / "config.json"
        cfg.write_text(json.dumps(config) + "\n")
        log = stack.enter_context((base / "report.json").open("w+b"))
        cmd = ["lake", "comparator", "--config", str(cfg), "--json"]
        print("+", *cmd, file=sys.stderr, flush=True)
        with sp.Popen(cmd, cwd=LEAN, env=dict(os.environ, TMPDIR=str(tmp)), stdout=log) as proc:
            streams = observe(proc, tmp, stack)
            rc = proc.wait()
        log.seek(0)
        raw = log.read()
        try:
            result = json.loads(raw, object_pairs_hook=unique)
            check_judgements(result, config)
            require(rc == 0, f"lake comparator exited {rc}")
        except Exception:
            sys.stderr.buffer.write(raw + b"\n")
            raise
        exports = dict(inspect_export(f) for f in streams)
        require(set(exports) == {"Challenge", "Solution"}, "missing actual comparator export")
        return {"lake_comparator": result, "exit": rc, "exports": exports}


def main():
    os.environ["GIT_TERMINAL_PROMPT"] = "0"
    require(sys.version_info >= (3, 11), "use Python 3.11 or newer")
    targets(LEAN / "comparator.json")
    prefix, tools = prepare()
    result = judge(prefix)
    check_deps(check_config(), True)
    result["tools"] = tools
    print(json.dumps(result, ensure_ascii=False))


if __name__ == "__main__":
    main()
