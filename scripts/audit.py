"""Build the pinned project and audit each public statement from a fresh importer."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
MODULES = ["TranslationInvariant", "Extensions", "RealScalars", "Hardy", "Decay", "Growth", "HardyExtension", "HardyIndex", "HardyDivision", "Fourier", "Countable", "Commutant", "FamilyTopology", "Coordinates"]
LOCK = "58c6d92675d93a780d1d024facde5bed30d899562420ae0a9f2bc5fb60d97e13"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = set("""
TI.exists_pair_bounds
TI.exists_pair
TI.exists_translation_invariant_subspace
TI.weighted_shift_hyperinvariant
TI.shields_question_23
TI.gbws_hyperinvariant
TI.gbws_hyperinvariant_of_bounded
TI.finite_multiplicity_hyperinvariant
TI.matrix_weighted_shift_hyperinvariant
TI.discrete_group_left_invariant_subspace
TI.discrete_group_left_translations
TI.lcg_left_invariant_subspace
TI.lcg_left_translations
TI.lcg_left_invariant_subspace_add
TI.real_line
TI.hilbert_weighted_shift_hyperinvariant
TI.exists_translation_invariant_subspace_c0
TI.invertible_weighted_shift_not_unicellular
TI.hasNHS_of_shift
""".split())


def require(condition, problem):
    if not condition:
        raise ValueError(problem)


def run(*command, capture=False, cwd=LEAN):
    if not capture:
        print("+", *command, flush=True)
    return subprocess.run(command, check=True, cwd=cwd, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def check_config():
    require((LEAN / "lean-toolchain").read_bytes() == b"leanprover/lean4:v4.37.1\n",
            "unexpected Lean toolchain")
    lock_bytes = (LEAN / "lake-manifest.json").read_bytes()
    require(hashlib.sha256(lock_bytes).hexdigest() == LOCK, "dependency lock changed")
    lock = json.loads(lock_bytes)
    deps = lock["packages"]
    require(lock["name"] == "BilateralWeightedShifts" and lock["packagesDir"] == ".lake/packages"
            and len(deps) == 9 and all(d["type"] == "git" for d in deps), "invalid manifest")
    math = next(d for d in deps if d["name"] == "mathlib")
    require(math["inputRev"] == "v4.37.1" and math["rev"] == MATHLIB, "wrong Mathlib revision")
    # Check the complete configuration, including the order of targets and the only source.
    expected = ('name = "BilateralWeightedShifts"\n'
                'defaultTargets = ' + json.dumps(MODULES) + '\n\n'
                '[[require]]\nname = "mathlib"\n'
                'git = "' + math["url"] + '"\nrev = "v4.37.1"\n')
    expected += ''.join(f'\n[[lean_lib]]\nname = "{m}"\n' for m in MODULES)
    require((LEAN / "lakefile.toml").read_text() == expected, "check lakefile.toml")
    require(not (LEAN / "lakefile.lean").exists(), "unexpected second Lake configuration")
    require(set(LEAN.glob("*.lean")) == {LEAN / (m + ".lean") for m in MODULES},
            "project sources and verification targets differ")
    return deps


def source_digests():
    files = [LEAN / (m + ".lean") for m in MODULES]
    files += [ROOT / "scripts" / name for name in ("verify.sh", "audit.py", "replay.py")]
    return {f: hashlib.sha256(f.read_bytes()).digest() for f in files}


def check_deps(deps, must_exist):
    for entry in deps:
        folder = LEAN / ".lake" / "packages" / entry["name"]
        if not must_exist and not folder.exists():
            continue
        require(folder.is_dir(), f"missing {entry['name']}")
        def git(*args):
            return run("git", *args, cwd=folder, capture=True).strip()
        require(git("rev-parse", "HEAD") == entry["rev"], f"revision mismatch in {folder}")
        require(git("remote", "get-url", "origin").removesuffix(".git")
                == entry["url"].removesuffix(".git"), f"source mismatch in {folder}")
        require(not git("status", "--porcelain"), f"uncommitted dependency changes in {folder}")


def source_inventory():
    """Follow this project's single-line namespace and declaration headers."""
    names = {}
    for module in MODULES:
        text = (LEAN / (module + ".lean")).read_text()
        bad = re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|implementedBy)\b", text)
        require(not bad, f"prohibited construct in {module} at {bad}")
        stack = []
        for raw in text.splitlines():
            line = raw.strip()
            start = re.match(r"^namespace (\S+)", line)
            end = re.match(r"^end (\S+)", line)
            if start:
                stack.append(start[1])
            elif stack and end and end[1] == stack[-1]:
                stack.pop()
            decl = re.match(r"^(?:(?:@\[[^]]+\]|public|noncomputable|protected)\s+)*"
                            r"(?:theorem|lemma|def|abbrev|structure|inductive|opaque)\s+([^\s:({\[]+)", line)
            if decl:
                name = ".".join([*stack, decl[1]])
                require(name.startswith("TI.") and name not in names, f"unexpected declaration {name}")
                names[name] = module
        require(not stack, f"unclosed namespace in {module}")
    require(REQUIRED.issubset(names), f"missing public declarations {sorted(REQUIRED.difference(names))}")
    return names


def reference():
    """The declaration table pins the reviewed statements independently of source discovery."""
    lines = (ROOT / "docs" / "declarations.tsv").read_text().splitlines()
    require(lines[0] == "Declaration\tModule\tAxioms\tChecked type", "invalid declaration table")
    result = {}
    for line in lines[1:]:
        name, module, axioms, signature = line.split("\t")
        require(name not in result and module in MODULES, f"invalid reference row {name}")
        result[name] = (module, axioms, signature)
    return result


def public_names():
    inventory = source_inventory()
    expected = {name: row[0] for name, row in reference().items()}
    require(inventory == expected,
            f"declarations differ from the table: {sorted(inventory.items() ^ expected.items())}")
    return list(inventory)


def compare_results(results):
    expected = reference()
    require(results.keys() == expected.keys(), "incomplete declaration results")
    for name, result in results.items():
        _, axioms, signature = expected[name]
        require(" ".join(result["type"].split()) == signature, f"statement changed: {name}")
        require((", ".join(result["axioms"]) or "none") == axioms, f"axioms changed: {name}")


def parse_messages(output, names, first_line):
    messages = {}
    for raw in output.splitlines():
        msg = json.loads(raw)
        line = msg["pos"]["line"]
        require(msg["severity"] == "information" and not msg.get("isSilent")
                and line not in messages, f"unexpected diagnostic {msg}")
        messages[line] = msg["data"].strip()
    require(set(messages) == set(range(first_line, first_line + 2 * len(names))),
            "incomplete or unexpected audit output")
    results = {}
    for i, name in enumerate(names):
        line = first_line + 2 * i
        decl, ax = messages[line], messages[line + 1]
        require(re.match(re.escape(name) + r"(?:\.\{[^}]*\})?\s", decl) and " : " in decl.replace("\n", " "),
                f"unexpected #check result for {name}: {decl}")
        if ax == f"'{name}' does not depend on any axioms":
            items = []
        else:
            match = re.fullmatch(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]+)\]", ax)
            require(match, f"unexpected #print axioms result for {name}: {ax}")
            items = [s.strip() for s in match[1].split(",")]
            require(len(items) == len(set(items)) and set(items) <= ALLOWED, ax)
        results[name] = {"type": decl, "axioms": items}
    return results


def audit(names):
    with tempfile.TemporaryDirectory(prefix="shift-audit-") as directory:
        entry = Path(directory) / "Audit.lean"
        source = [f"import {module}" for module in MODULES]
        first_line = len(source) + 1
        for name in names:
            source.extend([f"#check {name}", f"#print axioms {name}"])
        entry.write_text("\n".join(source) + "\n")
        print(f"Checking {len(names)} declarations in a fresh process", flush=True)
        process = subprocess.run(["lake", "env", "lean", "--json", str(entry)], cwd=LEAN,
                                 text=True, stdout=subprocess.PIPE)
        if process.returncode:
            print(process.stdout, file=sys.stderr)
            process.check_returncode()
        results = parse_messages(process.stdout, names, first_line)
        for result in results.values():
            print(result["type"])
            print("  axioms =", result["axioms"])
        return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="also save checked types and axioms as JSON")
    opts = parser.parse_args()
    if opts.report:
        require(not opts.report.exists() and not opts.report.is_symlink(),
                "choose a new report path")
    deps = check_config()
    names = public_names()
    digests = source_digests()
    check_deps(deps, False)
    version = run("lean", "--version", capture=True).strip()
    print(version)
    require("version 4.37.1," in version, "unexpected active toolchain")
    run("lake", "--version")
    run("lake", "exe", "cache", "get")
    check_deps(deps, True)
    run("lake", "build", "TranslationInvariant", "Extensions")
    run("lake", "build")
    check_config()
    results = audit(names)
    compare_results(results)
    # Replay the complete modules, including private lemmas, from their imports.
    output = run("lake", "env", "leanchecker", "--verbose", *MODULES, capture=True)
    print(output, end="", flush=True)
    expected = sorted("replaying " + module for module in MODULES)
    require(sorted(output.splitlines()) == expected, "incomplete module replay")
    run(sys.executable, "-B", str(ROOT / "scripts" / "replay.py"))
    require(public_names() == names, "declarations changed during the audit")
    compare_results(results)
    check_config()
    check_deps(deps, True)
    require(source_digests() == digests, "a source file changed during verification")
    if opts.report:
        with opts.report.open("x") as output:
            output.write(json.dumps(results, ensure_ascii=False, indent=2) + "\n")
    print(f"Checked {len(results)} declarations, {len(MODULES)} modules replayed.")


if __name__ == "__main__":
    main()
