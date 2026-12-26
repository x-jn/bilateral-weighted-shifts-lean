"""Examine the nineteen specifications in an environment independent of all proof modules."""
import json
from pathlib import Path
import re
import subprocess
import tempfile

from audit import ALLOWED, LEAN, PROOF_MODULES, REGISTRY, require


def importer():
    """Read kernel declarations in a fresh process with only Challenge imported."""
    blocked = ", ".join("`" + module for module in PROOF_MODULES)
    targets = ", ".join("`" + name for name in REGISTRY)
    source = ["import Challenge", "open Lean in", "run_cmd do",
              f"  let blocked := #[{blocked}]", f"  let targets := #[{targets}]"]
    source.extend("""  let env ← getEnv
  for m in blocked do
    if (env.getModuleIdx? m).isSome then
      throwError "Challenge depends on {m}"
  let some idx := env.getModuleIdx? `Challenge | throwError "Challenge is missing"
  let data := env.header.moduleData[idx]!
  let imports := (data.imports.map (·.module)).filter (· != `Init)
  unless imports == #[`Mathlib] do
    throwError "unexpected direct imports in Challenge"
  unless data.constants.size == targets.size do
    throwError "unexpected number of declarations in Challenge"
  for name in targets do
    unless env.getModuleIdxFor? name == some idx do
      throwError "{name} does not belong to Challenge"
    let .thmInfo th ← getConstInfo name | throwError "{name} is not a theorem"
    if th.type.hasMVar || th.type.hasFVar || th.type.hasSorry then
      throwError "incomplete type for {name}"
    for ref in th.type.getUsedConstants do
      if env.getModuleIdxFor? ref == some idx then
        throwError "{name} depends on another specification"
    let mut body := th.value.consumeMData
    while body.isLambda do
      body := body.bindingBody!.consumeMData
    unless body.isNonSyntheticSorry && body.getSorry? == some body do
      throwError "expected an explicit placeholder as the entire proof of {name}"
  logInfo "Checked isolated specification declarations"
""".splitlines())
    first = len(source) + 1
    for name in REGISTRY:
        source.extend([f"#check {name}", f"#print axioms {name}"])
    return "\n".join(source) + "\n", first


def check_messages(output, first, solution):
    """Accept the intentional specification holes here, never in the proof audit."""
    require(solution.keys() == REGISTRY.keys(), "expected the nineteen checked Solution rows")
    messages = {}
    for line in output.splitlines():
        row = json.loads(line)
        pos = row["pos"]["line"]
        require(row["severity"] == "information" and not row.get("isSilent")
                and pos not in messages, f"unexpected Challenge diagnostic {row}")
        messages[pos] = row["data"].strip()
    require(messages.pop(3, None) == "Checked isolated specification declarations",
            "missing Challenge import or proof-body check")
    require(set(messages) == set(range(first, first + 2 * len(REGISTRY))),
            "incomplete or unexpected Challenge output")
    axiom_rows = {}
    for i, name in enumerate(REGISTRY):
        signature = messages[first + 2 * i]
        axioms = messages[first + 2 * i + 1]
        proof = solution[name]
        require(re.match(re.escape(name) + r"(?:\.\{[^}]*\})?\s", signature)
                and signature.split() == proof["type"].split(), f"Challenge type mismatch for {name}")
        proof_axioms = set(proof["axioms"])
        require(proof_axioms <= ALLOWED and len(proof_axioms) == len(proof["axioms"]),
                f"invalid Solution axioms for {name}")
        match = re.fullmatch(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]+)\]", axioms)
        require(match, f"unexpected specification axiom report for {name}")
        items = [item.strip() for item in match[1].split(",")]
        require(len(items) == len(set(items)) and set(items) == proof_axioms | {"sorryAx"},
                f"unexpected specification axioms for {name}: {items}")
        axiom_rows[name] = items
    return {"module": "Challenge", "theorem_names": list(REGISTRY),
            "imports": ["Mathlib"], "project_imports": [], "types_match_solution": True,
            "placeholder_axioms": ["sorryAx"], "axioms": axiom_rows}


def check_challenge(solution):
    """Inspect a built Challenge without importing Solution or running a build."""
    source, first = importer()
    with tempfile.TemporaryDirectory(prefix="shift-spec-") as temp:
        entry = Path(temp) / "ReadChallenge.lean"
        entry.write_text(source, encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", "--json", str(entry)],
                                cwd=LEAN, text=True, stdout=subprocess.PIPE)
        require(result.returncode == 0, f"Challenge import check failed\n{result.stdout}")
    return check_messages(result.stdout, first, solution)
