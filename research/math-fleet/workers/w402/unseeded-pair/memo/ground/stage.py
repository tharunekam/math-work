"""Reproduce the exact ground equation and stage its pinned Init-only closure."""
from pathlib import Path
import hashlib
import json
import re
import shutil
import sys

HERE = Path(__file__).resolve().parent
WORKER = HERE.parents[2]
STAGE = Path(sys.argv[1]).resolve()
CONTRACT = json.loads((HERE / "contract.json").read_bytes())


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def definition(source, name):
    match = re.search(r"^(?:noncomputable )?def " + re.escape(name) + r"(?=\s|:)", source, re.M)
    if match is None:
        raise ValueError("missing original definition " + name)
    lines = source[match.start():].split("\n")
    end = len(lines)
    stop = r"^(?:(?:private |noncomputable )*(?:theorem|def|abbrev|structure|inductive)|namespace |end(?: |$)|open |variable |#|/--|/-!)"
    for index in range(1, len(lines)):
        if re.search(stop, lines[index]):
            end = index
            break
    return "\n".join(lines[:end]).rstrip() + "\n"


sources = {}
for row in CONTRACT["source_modules"]:
    raw = (WORKER / row["path"]).read_bytes()
    if digest(raw) != row["sha256"]:
        raise ValueError("original source differs " + row["name"])
    sources[row["name"]] = raw.decode("utf8")
for row in CONTRACT["definitions"]:
    raw = definition(sources[row["module"]], row["name"]).encode("utf8")
    if len(raw) != row["bytes"] or digest(raw) != row["definition_sha256"]:
        raise ValueError("original computational declaration differs " + row["name"])

compute = (
    "import PlacedBundle\nimport RowClasses\nimport TargetPruning\nimport MarkedCopy\n"
    "import MemoResult\nimport PackedMemo\n\n"
    "/-! The exact computational declarations used by the complete graph-certificate equation. -/\n"
)
for group in CONTRACT["groups"]:
    compute += "\nnamespace " + group["namespace"] + "\n\n"
    for opened in group["opens"]:
        compute += "open " + opened + "\n\n"
    for module, name in group["defs"]:
        compute += definition(sources[module], name) + "\n"
    compute += "end " + group["namespace"] + "\n"

original = sources["FullMemoCheck"]
begin = original.index("theorem full_checked")
finish = original.index("\ntheorem bounded_unrealizable", begin)
checked = original[begin:finish].rstrip() + "\n"
ground = (
    "import ComputeMemo\nimport GraphMemoData\n\n"
    "/-! The complete original finite equation under the pinned ordinary kernel. -/\n"
    "namespace W402.ConcreteMemo\n\n"
    "open W402.GrowthProgram W402.MemoProof\n\n"
    "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"
    + definition(original, "initialBoard") + "\n"
    + definition(original, "fullProgram") + "\n"
    + checked + "\nend W402.ConcreteMemo\n\n"
    "#print axioms W402.ConcreteMemo.full_checked\n"
)
for name, source in {"ComputeMemo": compute, "ComputeMemoCheck": ground}.items():
    raw = source.encode("utf8")
    if digest(raw) != CONTRACT["generated"][name] or raw != (HERE / (name + ".lean")).read_bytes():
        raise ValueError("ground reproduction differs " + name)

inputs = json.loads((HERE / "kernel-inputs.json").read_bytes())
for name, row in inputs.items():
    raw = (WORKER / row["path"]).read_bytes()
    if digest(raw) != row["sha256"]:
        raise ValueError("kernel input differs " + name)
    target = STAGE / row["path"]
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)
harness = STAGE / "local-balls"
harness.mkdir(parents=True, exist_ok=True)
checker = (WORKER / "local-balls/verify_modules.py").read_bytes()
if digest(checker) != CONTRACT["checker_sha256"]:
    raise ValueError("original strict checker differs")
(harness / "verify_modules.py").write_bytes(checker)
shutil.copyfile(HERE / "kernel-inputs.json", harness / "kernel-inputs.json")
(STAGE / "reproduction.json").write_text(json.dumps(CONTRACT, indent=2) + "\n")
print("W402_GROUND_REPRODUCTION " + json.dumps(CONTRACT["generated"]), flush=True)
