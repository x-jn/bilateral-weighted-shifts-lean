"""Replay a closed export with the checkers bundled with the pinned Lean release."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from audit import ALLOWED, LEAN, PROOF_MODULES, REGISTRY, public_names, require, run, solution_names


def validate_export(source, roots):
    """Resolve names in lean4export v3, checking actual declarations, not references."""
    names = {0: ""}
    goals = set(roots)
    require(goals and len(goals) == len(roots), "empty or duplicate export roots")
    pending = goals.copy()

    def record(name, kind):
        if name in REGISTRY:
            require(kind == "thm", f"Solution root is not a theorem: {name}")
        if name in goals:
            require(name in pending, f"duplicate exported declaration {name}")
            pending.remove(name)

    axioms = set()
    with source.open("rb") as f:
        metadata = json.loads(next(f))["meta"]
        require(metadata["lean"]["version"] == "4.37.1"
                and metadata["format"]["version"] == "3.1.0", metadata)
        for line in f:
            # The expression and universe tables are read by the kernels.
            if line.startswith((b'{"ie":', b'{"il":')) or b'"ie":' in line or b'"il":' in line:
                continue
            obj = json.loads(line)
            if "in" in obj:
                entry = obj.get("str", obj.get("num"))
                prefix = names[entry["pre"]]
                part = str(entry.get("str", entry.get("i")))
                names[obj["in"]] = prefix + "." + part if prefix else part
            elif "axiom" in obj:
                axioms.add(names[obj["axiom"]["name"]])
            elif "inductive" in obj:
                for item in obj["inductive"]["types"]:
                    record(names[item["name"]], "inductive")
            else:
                for key in ("def", "thm", "opaque"):
                    if key in obj:
                        record(names[obj[key]["name"]], key)
    require(not pending, f"export omitted {sorted(pending)}")
    require(axioms <= ALLOWED, f"unexpected exported axioms {axioms}")
    print("Exported", len(roots), "roots with axioms", ", ".join(sorted(axioms)), flush=True)


def mac_checkers(directory, source):
    # The command lines match Lake/CLI/Check.lean in Lean 4.37.1. Run one at a time.
    prefix = Path(run("lean", "--print-prefix", capture=True).strip()) / "bin"
    config = directory / "nanoda.json"
    config.write_text(json.dumps({
        "use_stdin": False, "export_file_path": str(source),
        "permitted_axioms": sorted(ALLOWED), "unpermitted_axiom_hard_error": True,
        "num_threads": int(os.environ.get("LEAN_NUM_THREADS", "4")),
        "nat_extension": True, "string_extension": True,
    }))
    commands = [
        ("leanchecker", "--from-export", source),
        ("leanchecker-paranoid", "--from-export", source),
        ("lean4lean", "--import", source),
        ("nanoda_bin", config), ("con-leche", source), ("con-ron", source),
    ]
    env = {"HOME": str(directory), "PATH": "/usr/bin:/bin", "LEAN_ABORT_ON_PANIC": "1",
           "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "4")}
    profile = "(version 1) (allow default) (deny network*) (deny file-write*)"
    for name, *args in commands:
        print("+", name, flush=True)
        subprocess.run(["/usr/bin/sandbox-exec", "-p", profile, prefix / name, *args],
                       check=True, cwd=directory, env=env)
        print(name, "accepted the export (exit 0)", flush=True)


def main():
    roots = public_names() + solution_names()
    with tempfile.TemporaryDirectory(prefix="shift-export-") as scratch:
        directory = Path(scratch).resolve()
        source = directory / "proofs.ndjson"
        print("Exporting proof dependencies with leanexport", flush=True)
        with source.open("wb") as f:
            subprocess.run(["lake", "env", "leanexport", *PROOF_MODULES, "--", *roots],
                           stdout=f, cwd=LEAN, check=True)
        digest = hashlib.sha256()
        with source.open("rb") as f:
            for block in iter(lambda: f.read(1024 * 1024), b""):
                digest.update(block)
        print("NDJSON SHA-256", digest.hexdigest(), flush=True)
        validate_export(source, roots)
        if sys.platform == "darwin":
            # Lake requires Linux namespaces even in --from-export mode.
            mac_checkers(directory, source)
        else:
            run("lake", "check", "--paranoid", "--from-export", str(source))
    print("All six export checks passed.")


if __name__ == "__main__":
    main()
