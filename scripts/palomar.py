"""Check this project's committed snapshot with pinned local Palomar tools."""
import argparse
import csv
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tarfile
import tempfile

from audit import (ROOT, LEAN, MODULES, LAKE_MODULES, REGISTRY, MATHLIB, check_config,
                   public_names, require, solution_names)
from comparator import AXIOMS, LEAN_COMMIT, check_judgements, digest, targets, unique

PINS = {
    "PalomarPolicy": "248e2df9927bb3af9d2c7f6fa92f31b62dbd559f",
    "PalomarTemplate": "40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6",
    "PalomarSubmission": "e6254aed82dfc3bace3b4a7109c2c29a1cca56e8",
    "formalization.yaml": "99c678e569c7c4c0772db297c5ddd5e4c9b6322e",
}
PREVIOUS = "d831ca40aeacc04fefe71bdad2f018b47415b20d"
REVIEWED = "761d470ef8761d7129863b3cabfca7033baba6b903e2db356dface81e710c327"
BASELINE = {
    "paper/main.tex": "44929c75becc9b56be8dd80d5df5b0a439855b53cefe6c8b4e9e0ce51504788f",
    "paper/paper.pdf": "efc78fc8ccdbd575fe51de8505459018678855186ff6568fc4d7a182692c4ebc",
    "dist/bilateral-weighted-shifts-hexagon.zip": "3d5587fa6448798b8ee49623181cad30ff8437e2d932b724844d8ef1c1e0de22",
    "docs/verification.md": "83ca8c7003d9dbc295a9879b8f33707d219473dd7a004fd3a9b172c8e6d542eb",
    "docs/coverage.tsv": "8e1bead3a2e50fdd2d0ed15c294f42b9e242bd14ce58b6b3e53b0118e7ab935a",
    "docs/declarations.tsv": "289a77ff7e3538223dad39bd36c948074f8b38005d05643c1897cdb1c9557df6",
    "LICENSE": "9ba9550ad48438d0836ddab3da480b3b69ffa0aac7b7878b5a0039e7ab429411"
}


def git(root, *args):
    return sp.check_output(["git", *args], cwd=root, text=True).strip()


def clean_commit(root):
    require(not git(root, "status", "--porcelain", "--untracked-files=all"),
            f"expected a clean Git checkout at {root}")
    return git(root, "rev-parse", "--verify", "HEAD")


def snapshot(commit, dest):
    """Materialize only the named tree, rejecting links, extra files and stale working copies."""
    tracked = set(git(ROOT, "ls-tree", "-r", "--name-only", commit).splitlines())
    archive = sp.check_output(["git", "archive", "--format=tar", commit], cwd=ROOT)
    seen = set()
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as tar:
        for entry in tar:
            if entry.isdir():
                continue
            rel = Path(entry.name)
            require(entry.isfile() and not rel.is_absolute()
                    and not {"..", ".git", ".lake"}.intersection(rel.parts)
                    and entry.name in tracked and entry.name not in seen, f"unsafe path {rel}")
            data = tar.extractfile(entry).read()
            require(not (ROOT / rel).is_symlink() and (ROOT / rel).read_bytes() == data,
                    f"working copy differs at {rel}")
            (dest / rel).parent.mkdir(parents=True, exist_ok=True)
            (dest / rel).write_bytes(data)
            seen.add(entry.name)
    require(seen == tracked, "Git archive omits a tracked file")
    return archive


def pinned_tools():
    upstream = Path(os.environ["PALOMAR_UPSTREAM"]).resolve()
    for project, rev in PINS.items():
        folder = upstream / project
        require(clean_commit(folder) == rev, f"expected {project} at {rev}")
    sys.path.insert(0, str(upstream / "PalomarSubmission"))
    from scripts import source_requirements, submission_contract, verify_submission
    return upstream, source_requirements, submission_contract, verify_submission


def metadata_check(root, upstream, contract, verify, config):
    from jsonschema import Draft7Validator
    from referencing import Registry, Resource

    path = root / "lean/formalization.yaml"
    doc = contract.load_formalization_metadata(path)
    provenance = contract.normalized_provenance(doc)
    require(provenance["repository_role"] == "substantive-development"
            and provenance["result_origin"] == "source-based", "wrong provenance")
    schemas = {}
    registry = Registry()
    for name in ("v0.3", "v0.4", "formalization"):
        source = upstream / "formalization.yaml/schema" / (name + ".schema.json")
        schema = json.loads(source.read_bytes())
        Draft7Validator.check_schema(schema)
        registry = registry.with_resource(schema["$id"], Resource.from_contents(schema))
        schemas[name] = schema
    for name in ("v0.4", "formalization"):
        Draft7Validator(schemas[name], registry=registry).validate(doc)
    require(not re.search(r"(?i)\b(TODO|FIXME|TBD|placeholder|example\.com|template)\b|<[^>]*here>",
                          path.read_text()), "placeholder in metadata")
    project, status = doc["project"], doc["status"]
    require(doc["version"] == "v0.4" and doc["review"]["status"] == "agent-reviewed"
            and REVIEWED in doc["review"]["notes"], "unexpected review record")
    require(project["authors"] == project["responsible_maintainers"] == ["Jianuo Xu"]
            and doc["classification"] == {"arxiv": ["math.FA"],
                                          "msc2020": ["47A15", "47B37", "43A15", "46E30"]},
            "unexpected attribution or classification")
    require(status["sorry_count"] == status["sorry_in_definitions"] == 0
            and status["axioms"] == AXIOMS, "wrong proof scope")
    paper = doc["sources"][0]
    title = "Every bilateral weighted shift has a nontrivial hyperinvariant subspace"
    require(paper["id"] == "sha256:" + BASELINE["paper/main.tex"] and paper["type"] == "paper"
            and paper["relationship"] == "formalizes" and paper["authors"] == project["authors"]
            and paper["title"] == project["name"] == title, "paper identification changed")
    require(doc["related_formalizations"][0]["id"] ==
            f"https://github.com/x-jn/bilateral-weighted-shifts-lean/tree/{PREVIOUS}/lean"
            and doc["sources"][1]["id"] == "https://hexagonmath.org/2612.07899v1",
            "missing earlier proof or earlier paper")
    require(doc["automation"]["methods"] == [
        dict(method="agent", framework="Codex", models=["Astra 6.3"],
             tool_setup="Codex with Astra 6.3 Ultra"),
        dict(method="agent", framework="Claude Code", models=["Opus 5.6"],
             tool_setup="Claude Code with Opus 5.6")], "automation disclosure changed")
    with (root / "docs/declarations.tsv").open() as stream:
        declarations = {r["Declaration"]: r["Module"] for r in csv.DictReader(stream, delimiter="\t")}
    entries = doc["alignment"]["statements"]
    require([entry["lean"] for entry in entries] == config["theorem_names"]
            and doc["alignment"]["namespace"] == "BWSRegistry", "alignment and targets differ")
    for entry in entries:
        proof = REGISTRY[entry["lean"]]
        require(entry["implementation"] == proof and entry["module"] == "Solution"
                and entry["implementation_module"] == declarations[proof] and entry["source"]
                and entry["status"] == "proved", f"wrong source mapping for {proof}")
    license_path = verify.repository_license_file(root)
    bundle = os.environ.get("PALOMAR_BUNDLE") or shutil.which("bundle")
    require(bundle, "set PALOMAR_BUNDLE to Bundler for the pinned Gemfile.lock")
    spdx = verify.detect_spdx_identifier(license_path, Path(bundle).resolve())
    require(spdx == project["license"] == "CC-BY-4.0", "license mismatch")
    return {"version": doc["version"], "review": doc["review"]["status"],
            "automation": doc["automation"]["methods"], "license": spdx,
            "result_origin": provenance["result_origin"], "repository_role": provenance["repository_role"]}


def inspect_interfaces(project, config):
    challenge = (project / "Challenge.lean").read_text()
    solution = (project / "Solution.lean").read_text()
    require(len(challenge.encode()) <= 32 * 1024 and len(challenge.splitlines()) <= 300,
            "Challenge exceeded the review budget")
    # The two modules intentionally have the same type text. Only the public
    # Mathlib import and one isolated proof hole per target are allowed here.
    def declarations(source, template):
        preamble, body = source.split("namespace BWSRegistry\n")
        imported = "Mathlib" if template else "FibreResults"
        preamble = re.sub(r"/-!.*?-/", "", preamble, flags=re.S)
        require(preamble.split() == f"module public import {imported} public section open scoped ENNReal open MeasureTheory".split(),
                f"unexpected header, expected {imported}")
        require(body.rstrip().endswith("end BWSRegistry"), "unclosed namespace")
        body = body.rstrip().removesuffix("end BWSRegistry")
        if template:
            require(len(re.findall(r"^/-- ", body, re.M)) == len(REGISTRY), "missing theorem docs")
            body = re.sub(r"/-- .*?-/", "", body, flags=re.S)
        parts = re.split(r"^theorem ", body, flags=re.M)
        require(not parts[0].strip() and len(parts) == len(REGISTRY) + 1, "wrong declaration count")
        signatures = []
        for name, part in zip(config["theorem_names"], parts[1:], strict=True):
            signature, proof = part.rstrip().split(" := by\n")
            require(name == "BWSRegistry." + signature.split()[0], f"expected {name}")
            require(not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|def|opaque|native_decide)\b", signature),
                    f"prohibited type for {name}")
            if template:
                require(proof == "  sorry", f"expected a single proof hole in {name}")
            else:
                require(proof.startswith("  exact " + REGISTRY[name] + " ") and "\n" not in proof,
                        f"unexpected proof of {name}")
            signatures.append(signature)
        return signatures
    require(declarations(challenge, True) == declarations(solution, False), "source signatures differ")
    # Bind the independent semantic review to the files it covered. Comparator
    # and the kernel checks still run independently on the full submitted data.
    reviewed = {
        "Challenge.lean": "761d470ef8761d7129863b3cabfca7033baba6b903e2db356dface81e710c327",
        "Solution.lean": "f67645dead1dcf32e6c2b6a2e3888355d8016d7c2847e2b9bf2da5206120fbd4",
        "TranslationInvariant.lean": "963d82cc71bf0682b644febe2f2b283a9585705839d934a04e44ea7e7f9cb091",
        "Extensions.lean": "082edf3d5994260ca737f044944bfb7efd97deb6b6416e4305111a6edae1f54c",
        "RealScalars.lean": "7f7dda7c33856c8ee86a056157384afb6046df5b65723c5b7224d3b87f95217a",
        "FibreRange.lean": "d92f48b97348e37a9c3a818b2f6be911496ee3e7b94edcbb75ccb97ac000d0a5",
        "FibreBound.lean": "8808485f188712580d79b2ba53febf85b9c24c61dcdbb2c9efc031a433344c83",
        "FibrePair.lean": "16b9711e9b075dac5c6513aaaf92b645f026d7afaac48d0fb7b782bea33c540c",
        "FibreCondition.lean": "c15dcc115734ff6e4dd8ff85607ded3a69e16caa19a22afc5de5e8629e6ea943",
        "FibreSimilarity.lean": "2ad4a8bc94253718675e2476287d610a8174d873ee64a39bd9dbd91ea0561b1c",
        "FibreShift.lean": "1b115b68a3a664cee746b2a8f115248c8f432b271c3479c692518f4cee0862cb",
        "FibreResults.lean": "e9e77f3004117b478ecf343b4b92923926b908c185f63807be14da13a8176021",
        "Reflection.lean": "e1887fc1216ca4dc1c602fd348551aca2288da4bb3ba3d0dac5ab6d42d06a92e",
        "WeightGrowth.lean": "74b80de3f72d72996d1c14fcf3fbb52a6cd6074b2e5498e8d9b72b41ee0fa7ba"
    }
    require({name: digest(project / name) for name in reviewed} == reviewed,
            "reviewed mathematical sources changed, repeat the semantic review")
    return {"lines": len(challenge.splitlines()), "bytes": len(challenge.encode()), "reviewed": reviewed}


def preflight(root):
    root = root.resolve()
    upstream, source, contract, verify = pinned_tools()
    from scripts.verso_toolchains import load_manifest, pinned_entry
    verify.validate_preservable_git_checkout(ROOT, "submitted source")
    verify.reject_committed_build_artifacts(root)
    size = verify.tree_size(root)
    require(0 < size <= verify.MAX_SOURCE_BYTES, "source outside Palomar's repository size limit")
    for relative, expected in BASELINE.items():
        require(digest(root / relative) == expected, f"preserved file changed: {relative}")
    paths = {}
    for rel in ("lean", "lean/comparator.json", "lean/formalization.yaml"):
        normalized = verify.normalized_repository_path(rel, rel)
        paths[rel] = verify.resolve_repository_path(
            root, normalized, rel, kind="directory" if rel == "lean" else "file")
    project = paths["lean"]
    config = targets(paths["lean/comparator.json"])
    require(verify.load_comparator_config(paths["lean/comparator.json"]) == config,
            "upstream Comparator configuration differs")
    interfaces = inspect_interfaces(project, config)
    deps = check_config()
    require(len(public_names()) == 349 and solution_names() == list(REGISTRY), "proof counts differ")
    info, issues = source.inspect_lean_sources(root)
    require(not issues, [str(issue) for issue in issues])
    files = sorted(root.rglob("*.lean"))
    require(info["files_checked"] == len(LAKE_MODULES)
            and files == sorted(project / f"{m}.lean" for m in LAKE_MODULES),
            "Lean source inventory mismatch")
    raw = sp.check_output(["lean", "--deps-json", *files], cwd=LEAN)
    entries = json.loads(raw)["imports"]
    headers = {}
    for path, entry in zip(files, entries, strict=True):
        header = verify.parse_lean_header(json.dumps({"imports": [entry]}))
        require(header.is_module, f"missing module header {path}")
        headers[path.stem] = list(header.imports)
    require(headers["Challenge"] == ["Mathlib"] and headers["Solution"] == ["FibreResults"],
            "invalid public imports")
    packages = verify.manifest_packages(project)
    require([(p["name"], p["revision"]) for p in packages] == [(d["name"], d["rev"]) for d in deps],
            "manifest package list differs")
    toolchain = (project / "lean-toolchain").read_text().strip()
    tag = verify.supported_toolchain(toolchain)
    require(tag == "v4.37.1" and LEAN_COMMIT in sp.check_output(
        ["lean", "--version"], cwd=LEAN, text=True), "toolchain mismatch")
    require(toolchain not in json.loads(
        (upstream / "PalomarSubmission/checker-revisions.json").read_bytes())["checkers"],
        "review Palomar checker override before using a bundled checker")
    verso = pinned_entry(toolchain, load_manifest())
    require(verso and verso["commit"], "toolchain outside the pinned rendering window")
    metadata = metadata_check(root, upstream, contract, verify, config)
    print(f"Static checks passed for {info['files_checked']} Lean sources, "
          f"{len(REGISTRY)} targets, {metadata['version']} and {metadata['license']}", flush=True)
    return dict(pins=PINS, tree_bytes=size, sources=info, imports=headers, challenge=interfaces,
                metadata=metadata, config=config, toolchain=toolchain, verso=verso["commit"],
                dependencies=packages, baseline=BASELINE)


def checked_dependencies(static):
    from scripts import verify_submission as verify
    packages = static["dependencies"]
    mathlib = verify.check_mathlib_toolchain(
        LEAN, packages, checkout=ROOT, project_toolchain=static["toolchain"],
        project_toolchain_path="lean/lean-toolchain")
    require(mathlib == [{"revision": MATHLIB, "toolchain": static["toolchain"]}],
            "unconfirmed Mathlib toolchain")
    for module in ("Challenge", "Solution"):
        require(not verify.shadowing_dependency(module, packages, source=LEAN, checkout=ROOT),
                f"a dependency shadows {module}")
    return mathlib


def save(path, data):
    with path.open("x") as stream:
        json.dump(data, stream, ensure_ascii=False, indent=2)
        stream.write("\n")


def host(out, static):
    from challenge import check_challenge
    from audit import compare_results
    report = out / "declarations.json"
    sp.run(["./scripts/verify.sh", "--report", report], cwd=ROOT, check=True)
    declarations = json.loads(report.read_bytes(), object_pairs_hook=unique)
    solution = {name: declarations.pop(name) for name in REGISTRY}
    compare_results(declarations)
    require(len(declarations) == 349 and all(set(r["axioms"]) == set(AXIOMS)
            for r in solution.values()), "invalid declaration audit")
    mathlib = checked_dependencies(static)
    for module in ("Challenge", "Solution"):
        sp.run(["lake", "build", module], cwd=LEAN, check=True)
    challenge = check_challenge(solution)
    sp.run(["./scripts/package-hexagon.sh", "--check"], cwd=ROOT, check=True)
    return dict(modules=MODULES, original=len(declarations), solution=list(solution),
                mathlib=mathlib, challenge=challenge, hexagon="verified")


def outcomes(result):
    from scripts.kernel_outcomes import con_ron_outcome, nanoda_outcome
    checks = result["report"]["kernel_reports"]
    receipts = {}
    for name, classify in [("con-ron", con_ron_outcome), ("nanoda", nanoda_outcome)]:
        step = checks[name]
        # Lake 4.37.1 records success only after the process exits with 0.
        require(step["judgement"] == "success", f"unsuccessful {name}")
        proc = step["output"]["proc"]
        receipt = classify(0, proc["stdout"], proc["stderr"])
        require(receipt["status"] == "accepted", f"ambiguous {name} receipt: {receipt}")
        receipts[name] = receipt
    return receipts


def guest(archive, vm, out, static):
    require(re.fullmatch("[a-zA-Z0-9][a-zA-Z0-9_.-]*", vm), "invalid Lima VM name")
    instance = json.loads(sp.check_output(["limactl", "list", "--json", vm]))
    settings = instance["config"]
    require(instance["name"] == vm and instance["status"] == "Running"
            and settings.get("plain") is True and not settings.get("mounts")
            and settings["ssh"].get("forwardAgent") is False
            and settings["ssh"].get("loadDotSSHPubKeys") is False,
            "use an isolated running Lima instance without mounts or SSH forwarding")
    bindir = os.environ.get("PALOMAR_LEAN_BIN", "")
    require(not bindir or re.fullmatch(r"/[a-zA-Z0-9_./+-]+", bindir), "invalid guest bin directory")
    # Plain Lima with no home mounts or agent forwarding. Send the checked
    # archive, never a checkout, a working directory, a token or a host cache.
    fingerprint = hashlib.sha256(archive).hexdigest()
    script = r"""
set -euo pipefail
umask 077
test "$(id -u)" != 0
test -z "${SSH_AUTH_SOCK:-}"
d=$(mktemp -d "$HOME/compare.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
cd "$d"
cat > input.tar
echo "$1  input.tar" | sha256sum --check --status
mkdir project
tar --no-same-owner -xf input.tar -C project
cd project
if test -n "$2"; then export PATH="$2:$PATH"; fi
LEAN_NUM_THREADS=2 ./scripts/verify-palomar.sh --linux
"""
    cmd = ["limactl", "shell", "--workdir", "/tmp", vm, "bash", "-c", script, "compare",
           fingerprint, bindir]
    print(f"Sending Git archive {fingerprint} to local VM {vm}", flush=True)
    run = sp.run(cmd, input=archive, stdout=sp.PIPE)
    (out / "linux.json").write_bytes(run.stdout)
    run.check_returncode()
    evidence = json.loads(run.stdout, object_pairs_hook=unique)
    config = dict(static["config"])
    config["external_kernels"] = evidence["lake_comparator"]["report"]["config"]["external_kernels"]
    require(set(config["external_kernels"]) == {"con-ron", "nanoda"}, "missing external checker")
    check_judgements(evidence["lake_comparator"], config)
    verdicts = outcomes(evidence["lake_comparator"])
    require(evidence["exit"] == 0 and evidence["tools"]["uid"] > 0, "bad guest status")
    require(evidence["tools"]["packages"] ==
            {dep["name"]: dep["revision"] for dep in static["dependencies"]}, "guest packages differ")
    exports = evidence["exports"]
    require(set(exports) == {"Challenge", "Solution"}, "missing export")
    for name, data in exports.items():
        require(data["theorems"] == sorted(REGISTRY) and data["bytes"] > 0
                and re.fullmatch("[0-9a-f]{64}", data["sha256"]), f"bad export {name}")
        print(f"{name} export SHA-256 {data['sha256']}")
    print("Sandboxed Comparator accepted all nine statements. Lean, con-ron and NanoDa succeeded.")
    return {"archive_sha256": fingerprint, "exports": exports, "outcomes": verdicts,
            "linux_report_sha256": digest(out / "linux.json")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--static", action="store_true", help="only run offline snapshot checks")
    mode.add_argument("--macos", action="store_true", help="explicit host stage without Linux")
    parser.add_argument("--out", type=Path, help="a new absolute report directory outside Git")
    args = parser.parse_args()
    require(sys.version_info >= (3, 11), "use Python 3.11 or newer")
    vm = os.environ.get("PALOMAR_LIMA_VM")
    if not (args.static or args.macos):
        require(vm and shutil.which("limactl"), "set PALOMAR_LIMA_VM and install limactl for a full run")
    if not args.static:
        require(sys.platform == "darwin", "run the host stage on macOS, use --linux in the guest")
    commit = clean_commit(ROOT)
    if args.out:
        out = args.out.resolve()
        require(args.out.is_absolute() and not out.is_relative_to(ROOT), "choose an external path")
        out.mkdir(mode=0o700)
    else:
        out = Path(tempfile.mkdtemp(prefix="bws-results-")).resolve()
    print(f"Checking {commit}\nReports in {out}", flush=True)
    with tempfile.TemporaryDirectory(prefix="bws-tree-") as scratch:
        archive = snapshot(commit, Path(scratch))
        static = preflight(Path(scratch))
        save(out / "static.json", static)
        record = {"commit": commit, "tree": git(ROOT, "rev-parse", "HEAD^{tree}"),
                  "static_sha256": digest(out / "static.json")}
        if not args.static:
            record["macos"] = host(out, static)
            if not args.macos:
                record["linux"] = guest(archive, vm, out, static)
        require(clean_commit(ROOT) == commit and snapshot(commit, Path(scratch)) == archive,
                "candidate changed during verification")
        record["scope"] = "static" if args.static else "macos" if args.macos else "full-local"
        save(out / "result.json", record)
        print(f"Completed {record['scope']} checks for {commit}", flush=True)


if __name__ == "__main__":
    main()
