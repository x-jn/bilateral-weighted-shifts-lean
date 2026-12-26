"""Optional native diagnostic for a trusted, already built macOS checkout.

This is a separate mode. It cannot produce a Linux or Palomar receipt.
The Lake sandbox has to be unavailable specifically for lack of namespaces.
The macOS profile denies networking and confines writes to scratch and .lake.
"""
from contextlib import ExitStack
import argparse
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

from audit import LEAN, ROOT, LAKE_MODULES, check_config, check_deps, require
from comparator import LEAN_COMMIT, STEPS, digest, inspect_export, observe, targets, unique


def native():
    require(sys.platform == "darwin" and os.geteuid() != 0, "requires a non-root macOS account")
    require(sys.version_info >= (3, 11), "use Python 3.11 or newer")
    deps = check_config()
    check_deps(deps, True)
    config = targets(LEAN / "comparator.json")
    prefix = Path(sp.check_output(["lean", "--print-prefix"], cwd=LEAN, text=True).strip())
    lake = prefix / "bin/lake"
    version = sp.check_output([prefix / "bin/lean", "--version"], text=True)
    require(LEAN_COMMIT in version, "unexpected Lean release")
    inputs = [m + ".lean" for m in LAKE_MODULES]
    inputs += ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "comparator.json"]
    def digests():
        return {name: digest(LEAN / name) for name in inputs}
    files = digests()
    commit = sp.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    require(not sp.check_output(["git", "status", "--porcelain", "--", *inputs], cwd=LEAN),
            "commit the proof inputs before checking")
    trial = sp.run([lake, "comparator", "--json"], cwd=LEAN, capture_output=True, text=True)
    reason = "error: `lake comparator` sandboxes the code it checks with `bwrap`, which needs Linux namespaces."
    print(f"Default lake comparator --json exited {trial.returncode}. {trial.stderr.strip()}", flush=True)
    require(trial.returncode == 2 and not trial.stdout and trial.stderr.strip() == reason,
            "did not get exactly the macOS namespace error")
    dotlake = LEAN / ".lake"
    require(dotlake.is_dir() and not dotlake.is_symlink(), "build the locked project first")
    with tempfile.TemporaryDirectory(prefix="bws-darwin-") as directory, ExitStack() as stack:
        base = Path(directory).resolve()
        tmp = base / "tmp"
        tmp.mkdir(mode=0o700)
        env = {"HOME": str(base), "TMPDIR": str(tmp), "LEAN_ABORT_ON_PANIC": "1",
               "PATH": f"{prefix / 'bin'}:/usr/bin:/bin", "GIT_TERMINAL_PROMPT": "0",
               "LEAN_NUM_THREADS": "1", "LC_ALL": "C"}
        profile = ("(version 1) (allow default) (deny network*) (deny file-write*) "
                   "(allow file-write* (literal \"/dev/null\") (subpath "
                   + json.dumps(str(dotlake)) + ") (subpath " + json.dumps(str(base)) + "))")
        argv = ["/usr/bin/sandbox-exec", "-p", profile, str(lake), "comparator",
                "--inadvisably-no-sandbox", "--json"]
        print("Starting native comparison under sandbox-exec. Lake's own sandbox is disabled.",
              flush=True)
        log = stack.enter_context((base / "report.json").open("w+b"))
        with sp.Popen(argv, cwd=LEAN, env=env, stdout=log) as proc:
            streams = observe(proc, tmp, stack)
            rc = proc.wait()
        log.seek(0)
        raw = log.read()
        try:
            data = json.loads(raw, object_pairs_hook=unique)
            report = data["report"]
            require(rc == 0 and data["judgement"] == "accepted" and data["sandboxed"] is False,
                    f"native comparison failed, exit {rc}")
            require(all(report["config"][k] == v for k, v in config.items())
                    and not report["config"].get("definition_names"), "changed comparison config")
            for step in STEPS:
                require(report[step]["judgement"] == "success", f"missing step {step}")
            ks = report["kernel_reports"]
            require(set(ks) == {"Lean default"} and ks["Lean default"]["judgement"] == "success",
                    "missing default kernel result")
        except Exception:
            sys.stderr.buffer.write(raw[-12000:] + b"\n")
            raise
        exports = dict(inspect_export(f) for f in streams)
        require(set(exports) == {"Challenge", "Solution"}, "missing exports")
    require(digests() == files, "inputs changed during comparison")
    check_deps(deps, True)
    return dict(scope="macos-local-only", commit=commit, inputs=files, lake_comparator=data,
                default_exit=trial.returncode, default_error=reason, exit=rc,
                exports=exports, macos_profile=profile)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path, help="new local JSON report")
    opts = parser.parse_args()
    require(not opts.out.exists() and not opts.out.is_symlink(), "choose an unused output name")
    result = native()
    with opts.out.open("x") as f:
        json.dump(result, f, ensure_ascii=False, indent=2)
        f.write("\n")
    print("Native comparison accepted. No Linux sandbox or remote verification.", flush=True)


if __name__ == "__main__":
    main()
