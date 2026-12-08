"""Prepare the repaired 29/8 proof for W843's original compiler and axiom auditor."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import sys


def imports_and_exports(text):
    imports, exports = [], []
    for line in text.splitlines():
        words = line.split()
        if words[:1] == ["public"]:
            words = words[1:]
        if words[:1] == ["import"]:
            if len(words) != 2:
                raise ValueError("Expected a single module on each import line")
            imports.append(words[1])
        if words[:2] == ["#print", "axioms"]:
            if len(words) != 3:
                raise ValueError("Expected one name in the axiom directive")
            exports.append(words[2])
    return imports, exports


baseline, proposals, destination = map(Path, sys.argv[1:])
family = Path("research/twenty-nine-eighths")
contract = json.loads((baseline / family / "contract.json").read_bytes())
original = contract["modules"]
additions = json.loads((proposals / "source-pins.json").read_bytes())
if "SieveModulusScale" not in additions or set(additions) - (set(original) | {"SieveModulusScale"}):
    raise ValueError("The replacement set contains an unknown module")
rows = {}
source_dir = destination / "sources"
source_dir.mkdir(parents=True)
closure = json.loads((proposals / "source-closure.json").read_bytes())
order = [r["module"] for r in closure["dependency_order"]]
actual_order = [n for n in ["SieveModulusScale", *original] if n in order]
if order != actual_order or not set(contract["roots"]) <= set(order):
    raise ValueError("The original theorem roots or module order have changed")
all_names = set(original) | {"SieveModulusScale"}
external = set()
for index, name in enumerate(order):
    if name in additions:
        pin = additions[name]
        path = proposals / (name + ".lean")
    else:
        pin = original[name]
        path = baseline / pin["source"]
    raw = path.read_bytes()
    git_hash = sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    source_hash = sha256(raw).hexdigest()
    if git_hash != pin["git_blob"] or source_hash != pin["sha256"]:
        raise ValueError(f"{name} differs from its pinned Git blob or SHA-256")
    text = raw.decode("utf-8")
    imports, exports = imports_and_exports(text)
    local = [m for m in imports if m in all_names]
    external.update(m for m in imports if m not in all_names)
    recorded = closure["dependency_order"][index]
    if git_hash != recorded["git_blob"] or local != recorded["imports"] or not set(local) <= set(order[:index]):
        raise ValueError(f"Dependency or source mismatch in {name}")
    if name in original:
        expected = original[name].get("exports")
        if expected is None:
            previous = (baseline / original[name]["source"]).read_text(encoding="utf-8")
            _, expected = imports_and_exports(previous)
        if len(expected) != original[name]["expected_reports"]:
            raise ValueError(f"Incorrect original export count in {name}")
    else:
        expected = ["Fleet687.Bonferroni.sieve_modulus_scale"]
    if exports != expected:
        raise ValueError(f"Unexpected exported declarations in {name}")
    target = source_dir / (name + ".lean")
    target.write_bytes(raw)
    rows[name] = dict(source=target.relative_to(destination).as_posix(), git_blob=git_hash,
                      sha256=source_hash, expected_reports=len(expected), exports=expected)

if sorted(external) != closure["external_imports"] or sum(r["expected_reports"] for r in rows.values()) != closure["axiom_directives"]:
    raise ValueError("Dependency closure or axiom directive count differs")
contract["modules"] = rows
contract["original_runs_to_reuse"] = []
out = destination / family
out.mkdir(parents=True)
(out / "contract.json").write_text(json.dumps(contract, indent=2) + "\n", encoding="utf-8")
