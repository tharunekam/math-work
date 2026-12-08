"""Rebuild the diagnostic modules from registered sources and the pinned Lean project."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args])


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("canonical", type=Path, help="upstream repository containing the authenticated base")
parser.add_argument("formal", type=Path, help="pinned formal-conjectures with compiled Mathlib")
parser.add_argument("output", type=Path, help="new or existing empty working directory")
parser.add_argument("--receipt", type=Path, default=Path(__file__).with_name("reduction-diagnostic.json"))
parser.add_argument("--packet", type=Path, default=Path(__file__).resolve().parents[1] / "odd-multiplier-reduction")
parser.add_argument("--prepare-only", action="store_true", help="verify and extract every source without running Lean")
args = parser.parse_args()
base = json.loads(args.receipt.read_bytes())
formal = args.formal.resolve()
stage = args.output.resolve()
if stage.exists() and any(stage.iterdir()):
    parser.error("output directory must be empty")
stage.mkdir(parents=True, exist_ok=True)
assert git(formal, "rev-parse", "HEAD").decode().strip() == base["formal"]
assert git(formal / ".lake/packages/mathlib", "rev-parse", "HEAD").decode().strip() == base["mathlib"]
sources = {}


def write(relative, data, expected):
    assert digest(data) == expected, relative
    dest = stage / relative
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(data)
    sources[str(relative)] = expected


root, balance, imports = base["source_slices"]
for row in (root, balance):
    if row == root:
        registered = git(formal, "show", base["formal"] + ":FormalConjectures/ErdosProblems/1052.lean")
    else:
        registered = git(args.canonical, "show", base["upstream"] + ":reductions/Erdos1052.erdos_1052.R1.lean")
    assert digest(registered) == row["source_sha256"]
    original = registered.decode().splitlines()
    decls = row["exact_declarations"]
    for decl in decls.values():
        src = "\n".join(original[decl["first_line"] - 1:decl["last_line"]])
        assert digest(src.encode()) == decl["complete_declaration_sha256"]
    if row == root:
        start = original.index("/-- A proper unitary divisor of $n$ is a divisor $d$ of $n$")
        body = "\n".join(original[start:decls["IsUnitaryPerfect"]["last_line"]])
        text = "import L18Imports\n\nnamespace Erdos1052\n\n" + body + "\n\nend Erdos1052\n"
    else:
        first = decls["mem_udiv"]["first_line"] - 1
        stop = decls["sum_udiv_eq_prod"]["last_line"]
        final = decls["prod_eq_two_mul"]
        subset = "\n".join(original[first:stop]) + "\n\n" + "\n".join(original[final["first_line"] - 1:final["last_line"]])
        ns = "OMA.R_Erdos1052_erdos_1052_R1"
        text = "import FormalConjectures.ErdosProblems.«1052»\n\nnamespace " + ns + "\n\n" + subset + "\n\nend " + ns + "\n"
    write(row["replay_path"], text.encode(), row["diagnostic_source_sha256"])
write(imports["replay_path"], imports["source_text"].encode(), imports["source_sha256"])

parent_source = git(args.canonical, "cat-file", "blob", base["parent_source_blob"])
head = parent_source.index(b"def H2 : Prop :=")
hypothesis = parent_source[head:parent_source.index(b"theorem main :", head)].rstrip() + b"\n"
assert digest(hypothesis) == base["parent_H2_bytes_sha256"]
interface = base["temporary_interface"].encode()
assert interface.count(hypothesis) == 1
parent_module = base["temporary_interface"].split("namespace OMA.")[1].splitlines()[0]
parent_path = Path("OMAReductions") / (parent_module + ".lean")
write(parent_path, interface, digest(interface))
for name, row in base["sources"].items():
    source = args.packet / ("proof.lean" if name == "CheckedOddTable" else "reduction.lean")
    write(Path(*name.split(".")).with_suffix(".lean"), source.read_bytes(), row["hash"])
(stage / "Audit.lean").write_text(base["audit"], encoding="utf-8")
print(json.dumps(sources, indent=2))
if args.prepare_only:
    raise SystemExit(0)

paths = [stage, formal / ".lake/build/lib/lean", *sorted((formal / ".lake/packages").glob("*/.lake/build/lib/lean"))]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS="1")
lean = shutil.which("lean")
checker = shutil.which("leanchecker")
assert lean and checker
version = subprocess.check_output([lean, "--version"], cwd=formal, env=env, text=True)
assert version == base["commands"][0]["stdout"]
modules = ["L18Imports", "FormalConjectures.ErdosProblems.1052", "OMAReductions.R_Erdos1052_erdos_1052_R1",
           "OMAReductions." + parent_module, *base["sources"]]
for module in modules:
    path = Path(*module.split(".")).with_suffix(".lean")
    flags = ["-j1", "-DwarningAsError=true"]
    if module in base["sources"] and module != "CheckedOddTable":
        flags += ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    subprocess.run([lean, *flags, "-o", str(path.with_suffix(".olean")), str(path)], cwd=stage, env=env, check=True)
subprocess.run([checker, "-v", *modules[1:]], cwd=stage, env=env, check=True)
audit = subprocess.check_output([lean, "-j1", "-DwarningAsError=true", "Audit.lean"], cwd=stage, env=env, text=True)
print(audit)
statements = re.findall(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])", audit)
expected = {s.split()[-1] for s in base["audit"].splitlines() if s.startswith("#print axioms ")}
assert set(row[0] for row in statements) == expected
for _, _, axioms in statements:
    assert {a.strip() for a in axioms.split(",") if a.strip()} <= {"propext", "Classical.choice", "Quot.sound"}
