"""Fast source checks for the repository's layout. Lean and Comparator run separately."""
import json
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]


def require(ok, detail):
    if not ok:
        raise SystemExit(detail)


sources = {}
for path in sorted(root.rglob("*.lean")):
    rel = path.relative_to(root)
    if any(part in {".lake", ".git"} for part in rel.parts):
        continue
    code = path.read_text()
    name = ".".join(rel.with_suffix("").parts).removeprefix("Vendor.")
    require(name not in sources, f"Duplicate module {name}")
    require(len(code.splitlines()) <= 10000, f"Oversized module {name}")
    require("404: Not Found" not in code, f"Missing source {name}")
    # Only the simple headers and unnested block comments in this project are supported.
    body = re.sub(r"/-.*?-/", "", code, flags=re.S)
    body = re.sub(r"--.*", "", body).strip()
    require(body.startswith("module\n"), f"Missing module header in {name}")
    imports = re.findall(r"^(?:(?:public|meta) )?import (\S+)", body, re.M)
    require(len(imports) == len(set(imports)), f"Repeated import in {name}")
    if name != "Challenge":
        require(not re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b", body, re.M), f"Check proof in {name}")
    sources[name] = (body, imports)
for name, (_, imports) in sources.items():
    for dep in imports:
        require(dep in sources or dep.split(".")[0] in {"Lean", "Mathlib"}, f"{name} cannot resolve {dep}")
if (root / ".git").exists():
    index = subprocess.check_output(["git", "ls-files", "--stage"], cwd=root, text=True)
    require(not re.search("^160000 ", index, re.M), "Git submodules cannot be submitted")

cfg = json.loads((root / "comparator.json").read_text())
require((cfg["challenge_module"], cfg["solution_module"]) == ("Challenge", "Solution"), "Module mismatch")
require(set(cfg["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}, "Check axiom policy")
require(not cfg.get("definition_names") and cfg.get("enable_nanoda") is True, "Check Comparator settings")
challenge, imports = sources["Challenge"]
require(imports == ["Mathlib"], "Challenge must import Mathlib alone")
raw = (root / "Challenge.lean").read_bytes()
require(len(raw) <= 100 * 1024 and len(raw.splitlines()) <= 1000, "Challenge exceeds size limit")
targets = cfg["theorem_names"]
require(len(targets) == len(set(targets)) == 30, "Expected 30 distinct comparison targets")
require(sources["Solution"][1] == ["Mathlib", "Farey", "Lean"], "Unexpected Solution imports")
audit = re.findall(r"``(FareyStatement\.\w+)", sources["Solution"][0])
metadata = (root / "formalization.yaml").read_text()
alignment = re.findall(r"^    - source: (.+)\n      lean: (FareyStatement\.\w+)$", metadata, re.M)
require(len(set(label for label, _ in alignment)) == 17, "Expected 17 paper labels")
require(targets == audit == [n for _, n in alignment], "Target, audit and metadata lists differ")
require(len(re.findall(r"\bsorry\b", challenge)) == len(targets), "Unexpected Challenge holes")
require(not re.search(r"\b(admit|axiom)\b", challenge), "Unexpected Challenge declaration")
proofs = "\n".join(body for n, (body, _) in sources.items() if n.startswith("Farey."))
# Match the concrete definitions in this Challenge to the same source declarations.
def definitions(code):
    return re.findall(r"^(?:noncomputable )?(?:def|abbrev) (\w+)([^\n]*(?:\n [^\n]*)*)", code, re.M)


actual_defs = dict(definitions(proofs))
declared = definitions(challenge)
require(len(declared) == len(dict(declared)) == 84, "Check the definition inventory")
require(declared == definitions(sources["Solution"][0]), "Solution definitions differ from Challenge")
for key, value in declared:
    require(actual_defs.get(key) == value, f"Definition mismatch for {key}")
for name in targets:
    pattern = r"^theorem " + re.escape(name.removeprefix("FareyStatement.")) + r"\s+(.+?) :="
    claimed = re.findall(pattern + r" by sorry$", challenge, re.M | re.S)
    actual = re.findall(pattern, proofs, re.M | re.S)
    wrapper = re.findall(pattern, sources["Solution"][0], re.M | re.S)
    require(wrapper == claimed, f"Wrapper mismatch for {name}")
    require(len(claimed) == 1 and claimed == actual and claimed[0] != ": True", f"Statement mismatch for {name}")
print(f"{len(sources)} modules, {len(targets)} matching statements and audit targets, 17 labels")
