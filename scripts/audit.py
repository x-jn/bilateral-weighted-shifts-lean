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
MODULES += ["FibreRange", "FibreBound", "FibrePair", "FibreCondition", "FibreSimilarity", "FibreShift", "FibreResults", "Reflection", "WeightGrowth"]
MODULES += ["SpectralCut", "StrongCalculus", "ProductRoots", "PositiveMeans", "ShiftGrowth"]
MODULES += ["HamidPearcy", "HardyExtremal", "HardyCompact", "HardyCyclic", "HardyMinimum"]
MODULES += ["HardySeparation", "HardyResult", "Variational", "AnalyticClosed", "HardyGenerated"]
MODULES += ["HardyPolynomial", "HardyCorollary", "AnalyticOrbit", "AnalyticResult", "BackwardResolvent"]
MODULES += ["ClosedOrbit", "Esterle", "HardyDensity", "HardyBoundary", "ShiftModels"]
MODULES += ["HardyCertificate", "AnalyticBoundary", "RootChain", "AnalyticCommutant", "EsterleCommutant"]
MODULES += ["HardyCommutant", "AnalyticIndex", "ShiftEquivalence", "HPExample"]
PROOF_MODULES = [*MODULES, "Solution"]
LAKE_MODULES = [*PROOF_MODULES, "Challenge"]
REGISTRY = {
    "BWSRegistry." + name: "TI." + name
    for name in (
        "shields_question_23", "hilbert_weighted_shift_hyperinvariant", "exists_pair_exact",
        "gbws_hyperinvariant", "finite_multiplicity_hyperinvariant", "lcg_left_action",
        "real_finite_multiplicity_hyperinvariant", "finite_multiplicity_similarity",
        "finite_rank_hyperinvariant",
        "root_subsequence_chain", "root_subsequence_hyperinvariant",
        "log_subsequence_hyperinvariant", "commuting_positive_hyperinvariant",
        "hamid_pearcy_problem_4_4", "hamid_pearcy_chain",
        "zero_free_noncyclic", "analytic_noncyclic",
        "esterle_division", "esterle_hyperinvariant",
    )
}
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
TI.real_finite_multiplicity_hyperinvariant
TI.finite_multiplicity_similarity
TI.finite_rank_hyperinvariant
TI.root_subsequence_chain
TI.root_subsequence_hyperinvariant
TI.log_subsequence_hyperinvariant
TI.commuting_positive_hyperinvariant
TI.hamid_pearcy_problem_4_4
TI.hamid_pearcy_chain
TI.zero_free_noncyclic
TI.analytic_noncyclic
TI.esterle_division
TI.esterle_hyperinvariant
TI.Hardy.zeroFree_noncyclic
TI.Hardy.single_generator
TI.Hardy.corollary
TI.Hardy.closest_functional
TI.Hardy.dominated_density_iff
TI.Hardy.dense_noncyclic
TI.analytic_separation
TI.analytic_boundary_iff
TI.Spectral.root_power_chain
TI.hamid_pearcy_complex
TI.hamid_pearcy_operator
TI.onto_not_hyperinvariant
TI.onto_of_hyperinvariant
TI.hyperinvariant_of_intertwining
TI.hyperinvariant_chain_of_intertwining
TI.hamid_pearcy_unitary_chain
TI.HPExample.fibre
TI.HPExample.hypotheses
TI.HPExample.constant_example
TI.Hardy.commutes_iff_mem_polynomial_closure
TI.Hardy.hyperinvariant_of_invariant
TI.Hardy.hyperinvariant_generator
TI.quotient_of_division
TI.esterle_two_spaces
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
                'defaultTargets = ' + json.dumps(PROOF_MODULES) + '\n\n'
                '[[require]]\nname = "mathlib"\n'
                'git = "' + math["url"] + '"\nrev = "v4.37.1"\n')
    expected += ''.join(f'\n[[lean_lib]]\nname = "{m}"\n' for m in LAKE_MODULES)
    require((LEAN / "lakefile.toml").read_text() == expected, "check lakefile.toml")
    require(not (LEAN / "lakefile.lean").exists(), "unexpected second Lake configuration")
    sources = {LEAN / (m + ".lean") for m in LAKE_MODULES}
    require(set(LEAN.glob("*.lean")) == sources
            and all(path.is_file() and not path.is_symlink() for path in sources),
            "project sources and Lake targets differ")
    for path in LEAN.iterdir():
        if path.name != ".lake" and path.is_dir():
            require(not any(path.rglob("*.lean")), f"unexpected nested sources in {path}")
    return deps


def source_digests():
    files = [LEAN / (m + ".lean") for m in PROOF_MODULES]
    files.append(ROOT / "docs" / "declarations.tsv")
    files.append(ROOT / "checks" / "Acceptance.lean")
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


def source_inventory(modules=MODULES, namespace="TI"):
    """Follow this project's single-line namespace and declaration headers."""
    names = {}
    for module in modules:
        text = (LEAN / (module + ".lean")).read_text()
        bad = re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|ofReduceBool|ofReduceNat|implemented_by|extern|implementedBy)\b", text)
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
                require(name.startswith(namespace + ".") and name not in names, f"unexpected declaration {name}")
                names[name] = module
        require(not stack, f"unclosed namespace in {module}")
    if namespace == "TI":
        require(REQUIRED.issubset(names), f"missing public declarations {sorted(REQUIRED.difference(names))}")
    return names


def solution_names():
    names = source_inventory(["Solution"], "BWSRegistry")
    require(set(names) == REGISTRY.keys(), "unexpected Solution declaration inventory")
    return list(REGISTRY)


def reference():
    """The declaration table pins the reviewed statements independently of source discovery."""
    data = (ROOT / "docs" / "declarations.tsv").read_bytes()
    original = b"".join(data.splitlines(keepends=True)[:337])
    require(hashlib.sha256(original).hexdigest()
            == "4d98f4032557927d708a010787c34b333985e7aa5462cbdaf2b7e3e22c1ab143",
            "the v1 declaration table changed")
    version_two = b"".join(data.splitlines(keepends=True)[:350])
    require(hashlib.sha256(version_two).hexdigest()
            == "289a77ff7e3538223dad39bd36c948074f8b38005d05643c1897cdb1c9557df6",
            "the v2 declaration table changed")
    require(hashlib.sha256(data).hexdigest()
            == "53cea33ee98fd839ccf83fd710de0ad24ffd2a5010ffc6f403d305511dca9faa",
            "the v3 declaration table changed")
    lines = data.decode("utf-8").splitlines()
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


def parse_messages(output, names, first_line, receipt=None):
    messages = {}
    for raw in output.splitlines():
        msg = json.loads(raw)
        line = msg["pos"]["line"]
        require(msg["severity"] == "information" and not msg.get("isSilent")
                and line not in messages, f"unexpected diagnostic {msg}")
        messages[line] = msg["data"].strip()
    if receipt is not None:
        line, status = receipt
        require(messages.pop(line, None) == status, "missing Lean audit receipt")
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


def importer(solution):
    """Inspect the actual import closure and compare elaborated types in Lean's kernel."""
    source = ["import " + module for module in (["Solution"] if solution else MODULES)]
    source.append("open Lean in")
    line = len(source) + 1
    source.extend("""run_cmd do
  let env ← getEnv
  if (env.getModuleIdx? `Challenge).isSome then
    throwError "proofs must not import Challenge"
""".splitlines())
    if solution:
        goals = ", ".join(f"(`{target}, `{original})" for target, original in REGISTRY.items())
        source.append(f"  let goals := #[{goals}]")
        source.extend("""  let some idx := env.getModuleIdx? `Solution | throwError "missing Solution"
  let decls := env.header.moduleData[idx]!.constants.filter fun c =>
    !c.name.isInternal && !isPrivateName c.name
  unless decls.size == goals.size do
    throwError "unexpected number of public declarations in Solution"
  for (target, original) in goals do
    unless env.getModuleIdxFor? target == some idx do
      throwError "{target} does not belong to Solution"
    let actual ← getConstInfo target
    let expected ← getConstInfo original
    match actual with
    | .thmInfo _ => pure ()
    | _ => throwError "{target} is not a theorem"
    unless actual.levelParams.length == expected.levelParams.length do
      throwError "universe count changed for {target}"
    let ty := expected.instantiateTypeLevelParams (actual.levelParams.map Level.param)
    match Lean.Kernel.isDefEq env {} actual.type ty with
    | .ok true => pure ()
    | _ => throwError "kernel type mismatch between {target} and {original}"
""".splitlines())
        status = f"Checked {len(REGISTRY)} Solution types against TI in the kernel"
    else:
        source.extend("""  if (env.getModuleIdx? `Solution).isSome then
    throwError "the original modules must not import Solution"
""".splitlines())
        status = "Original modules have independent imports"
    source.append(f'  logInfo "{status}"')
    return source, (line, status)


def audit(names, *, solution=False):
    with tempfile.TemporaryDirectory(prefix="shift-audit-") as directory:
        entry = Path(directory) / "Audit.lean"
        source, receipt = importer(solution)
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
        results = parse_messages(process.stdout, names, first_line, receipt)
        print(receipt[1])
        for result in results.values():
            print(result["type"])
            print("  axioms =", result["axioms"])
        return results


def audit_solution():
    # Read transitive axioms before the textual scan, including for a placeholder proof.
    results = audit(list(REGISTRY), solution=True)
    solution_names()
    expected = reference()
    for name, original in REGISTRY.items():
        require(", ".join(results[name]["axioms"]) == expected[original][1],
                f"Solution axioms differ from {original}")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="also save checked types and axioms as JSON")
    parser.add_argument("--check-solution", action="store_true",
                        help="build and audit only Solution, without the full project replay")
    opts = parser.parse_args()
    if opts.report:
        require(not opts.report.exists() and not opts.report.is_symlink(),
                "choose a new report path")
    deps = check_config()
    if opts.check_solution:
        require(not opts.report, "use --report with the complete verification")
        run("lake", "build", "Solution")
        audit_solution()
        return
    names = public_names()
    digests = source_digests()
    check_deps(deps, False)
    version = run("lean", "--version", capture=True).strip()
    print(version)
    require("version 4.37.1," in version, "unexpected active toolchain")
    run("lake", "--version")
    # Fetch the locked Mathlib cache only if the prescribed probe fails.
    try:
        run("lake", "--no-build", "build", "+Mathlib:olean")
    except subprocess.CalledProcessError:
        check_deps(deps, True)
        run("lake", "exe", "cache", "get")
        run("lake", "--no-build", "build", "+Mathlib:olean")
    check_deps(deps, True)
    run("lake", "build", "TranslationInvariant", "Extensions")
    run("lake", "build")
    check_config()
    results = audit(names)
    compare_results(results)
    solution = audit_solution()
    run("lake", "env", "lean", "-DwarningAsError=true", "../checks/Acceptance.lean")
    # Replay the complete modules, including private lemmas, from their imports.
    output = run("lake", "env", "leanchecker", "--verbose", *PROOF_MODULES, capture=True)
    print(output, end="", flush=True)
    expected = sorted("replaying " + module for module in PROOF_MODULES)
    require(sorted(output.splitlines()) == expected, "incomplete module replay")
    run(sys.executable, "-B", str(ROOT / "scripts" / "replay.py"))
    require(public_names() == names, "declarations changed during the audit")
    compare_results(results)
    check_config()
    check_deps(deps, True)
    require(source_digests() == digests, "a source file changed during verification")
    report = {**results, **solution}
    if opts.report:
        with opts.report.open("x") as output:
            output.write(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
    print(f"Checked {len(results)} TI declarations and {len(solution)} Solution theorems, "
          f"{len(PROOF_MODULES)} proof modules replayed.")


if __name__ == "__main__":
    main()
