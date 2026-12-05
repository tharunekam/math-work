"""Compile the dependency closure at the two checked out commits and audit the new declarations."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

current, previous, formal, out = map(lambda p: Path(p).resolve(), sys.argv[1:])
out.mkdir(exist_ok=True)
source = out / "sources"
source.mkdir()
roots = ["W19CommonBlockHits", "W61DiagonalBlockHits", "W61OmegaBlockSelection", "W61EventualCodegrees", "W61ChromaticWitness", "W61MeasureLimsup", "W61OrdinalProbability", "W61FractionalCompact", "W61FractionalRamsey", "W61FractionalWeights", "W61ColorableMarginals", "W61FractionalClassification", "W61ShiftCut", "W61FractionalSuborders", "W61SecondNeighborhoods", "Classification"]
audits = {
    "W61OmegaBlockSelection": ["W61OmegaBlockSelection.cofinal_selection", "W61OmegaBlockSelection.independent_copy", "W61OmegaBlockSelection.copy_of_bounded_sections"],
    "W61EventualCodegrees": ["W61EventualCodegrees.split_omega", "W61EventualCodegrees.simultaneous"],
    "W61ChromaticWitness": ["W61ChromaticWitness.notColorable", "W61ChromaticWitness.finite_witness"],
    "W61MeasureLimsup": ["W61MeasureLimsup.exists_event"],
    "W61OrdinalProbability": ["W61OrdinalProbability.omega_power"],
    "W61FractionalCompact": ["W61FractionalCompact.event_isClopen", "W61FractionalCompact.event_measurable", "W61FractionalCompact.exists_probability"],
    "W61FractionalRamsey": ["W61FractionalRamsey.independent_of_finite_marginals", "W61FractionalRamsey.reduce_to_unbounded"],
    "W61FractionalWeights": ["W61FractionalCompact.finiteMarginals_iff_normalizedCover"],
    "W61ColorableMarginals": ["W61FractionalCompact.finiteMarginals_of_colorable"],
    "W61FractionalClassification": ["W61FractionalClassification.classification"],
    "W61SecondNeighborhoods": ["W61SecondNeighborhoods.full_spheres", "W61SecondNeighborhoods.independent_of_sphere_marginals"],
    "W61FractionalSuborders": ["W61FractionalSuborders.hereditary_iff"],
    "W61ShiftCut": ["W61ShiftCut.finiteMarginals"],
    "Classification": ["Erdos592Research.assemble"],
    "W19CommonBlockHits": ["W19CommonBlockHits." + n for n in ("mem_hit", "hit_full", "localized", "distinct_witnesses")],
    "W61DiagonalBlockHits": ["W61DiagonalBlockHits." + n for n in ("mem_prune", "bounded_on_full_copy", "eventually_hits_blocks")],
}
ordered = {}
external = set()
def visit(module):
    if module in ordered:
        return
    paths = [current / (module + ".lean"), current / "candidates" / (module + ".lean")]
    if module.startswith("W19"):
        folders = ["drafts"] if module == "W19CommonTwoHop" else ["lean", "finite-model"]
        paths.extend(previous / folder / (module + ".lean") for folder in folders)
    path = next(p for p in paths if p.is_file())
    raw = path.read_bytes()
    for line in raw.decode().splitlines():
        m = re.match(r"^\s*(?:public\s+)?import\s+(.+)$", line)
        if m:
            for dep in m[1].partition("--")[0].split():
                if dep.startswith(("W19", "W61")):
                    visit(dep)
                else:
                    external.add(dep.replace("«", "").replace("»", ""))
    (source / (module + ".lean")).write_bytes(raw)
    ordered[module] = hashlib.sha256(raw).hexdigest()

for root in roots:
    visit(root)
(out / "inputs.json").write_text(json.dumps(ordered, indent=2) + "\n")
def run(command, cwd, env=None, log=None):
    print("$", *map(str, command), flush=True)
    r = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if log:
        (out / log).write_bytes(r.stdout)
    result = r.stdout.decode()
    print(result, flush=True)
    print("exit_status =", r.returncode, flush=True)
    r.check_returncode()
    return result
# Build the numbered source by path. Lake interprets a bare numeric module component as an index.
external.remove("FormalConjectures.ErdosProblems.592")
external.add("FormalConjecturesUtil")
run(["lake", "build", *["+" + s + ":olean" for s in sorted(external)]], formal, log="lake-build.log")
target_object = formal / ".lake/build/lib/lean/FormalConjectures/ErdosProblems/592.olean"
target_object.parent.mkdir(parents=True, exist_ok=True)
run(["lake", "env", "lean", "-o", str(target_object), "FormalConjectures/ErdosProblems/592.lean"],
    formal, log="registered-statement.log")
lean_path = run(["lake","env","printenv","LEAN_PATH"],formal).strip()
paths = [str((formal / p).resolve()) for p in lean_path.split(os.pathsep) if p]
env = {**os.environ,"LEAN_PATH":os.pathsep.join([str(source),*paths])}
lean = Path(run(["lake","env","lean","--print-prefix"],formal).strip()) / "bin/lean"
run([lean,"--version"],source,env,"lean-version.txt")
failures = []
for name in ordered:
    try:
        run([lean,"-DwarningAsError=true","-o",name+".olean",name+".lean"],source,env,name+".log")
    except subprocess.CalledProcessError:
        failures.append(name)
for root, names in audits.items():
    if root in failures:
        continue
    (source / "Audit.lean").write_text("import "+root+"\n\n/-! Dependency audit for the research declarations. -/\n\n"+"".join("#print axioms "+n+"\n" for n in names))
    result = run([lean,"-DwarningAsError=true","Audit.lean"],source,env,root+"-axioms.log")
    for name in names:
        m = re.search(r"^'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",result,re.M)
        if not m or set((m[1] or "").split(", ")) - {"","propext","Quot.sound","Classical.choice"}:
            raise ValueError("Unverified dependency list for "+name)

if failures:
    raise SystemExit("Modules failed: "+", ".join(failures))
