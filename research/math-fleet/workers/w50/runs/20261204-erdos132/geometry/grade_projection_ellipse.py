"""Compile the exact canonical statement, affine lattice dependencies and new projection results."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

evidence = Path(__file__).resolve().parent.parent
project, build, receipt = (Path(s).resolve() for s in sys.argv[1:])
build.mkdir(parents=True, exist_ok=True)
receipt.mkdir(parents=True, exist_ok=True)
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join(map(str, [build, project/".lake/build/lib/lean",
                                         *sorted((project/".lake/packages").glob("*/.lake/build/lib/lean"))]))
def output(args,cwd):
    return subprocess.check_output(args, cwd=cwd, env=env)
def head(cwd):
    return output(["git","rev-parse","HEAD"],cwd).decode().strip()
version = output(["lean","--version"],build).decode().strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
assert head(project)=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
mathlib = head(project/".lake/packages/mathlib")
assert mathlib=="0df444a360eaa60ab8c11dca51a86af692955474"
print(version, flush=True)
statement="dbd51d6176978b2a6a89be618e5deb0843295f57"
registry=build/"statement.git"
output(["git","init","--bare","--quiet",str(registry)],build)
output(["git","fetch","--no-tags","--quiet","https://github.com/lefttosolve2/open-math-agents.git",statement],registry)
modules = [["ProjectionSpecialization","geometry/ProjectionSpecialization.lean"],["EllipticTorsionChords","geometry/EllipticTorsionChords.lean"],["PlanarGram","finite/PlanarGram.lean"],["BichromaticFiber","incidence/BichromaticFiber.lean"],["BichromaticDiameter","incidence/BichromaticDiameter.lean"],["OMAStatements.S_erdos_132",None],["CollinearRare","lines/CollinearRare.lean"],["DyadicRare","incidence/DyadicRare.lean"],["GaussianDyadic","incidence/GaussianDyadic.lean"],["GaussianLatticeRare","incidence/GaussianLatticeRare.lean"],["IrrationalAspect","incidence/IrrationalAspect.lean"],["AffineLatticeRare","incidence/AffineLatticeRare.lean"],["ProjectionRare","geometry/ProjectionRare.lean"],["SecondDistanceDirections","geometry/SecondDistanceDirections.lean"],["SecondStarMetric","geometry/SecondStarMetric.lean"]]
expected = {
    "ProjectionSpecialization":{"finite_dual","finite_coordinates","projected_square"},
    "ProjectionRare":{"reflected_coordinates","horizontal_gap"},
    "SecondDistanceDirections":{"midpoint_identity","double_square","fourth_site_impossible","no_opposite","frequent_pin","rare_of_two_directions"},
    "SecondStarMetric":{"recover","in_subfield","every_square_in_field","normalized_det","positive_shape"},
    "EllipticTorsionChords":{"chord_difference","circle_chord_factor","ellipse_axis_factor",
        "excludes_equal_argument","pencil_is_monic","dyad_difference_det","parallel_diameter_unique",
        "uniform_hull_cut","torsion_total_cut","odd_total_cut"},
}
approved={"propext","Classical.choice","Quot.sound"}
results = {}
for module, src in modules:
    file=module.replace(".","/")+".lean"
    target=build/file
    target.parent.mkdir(parents=True,exist_ok=True)
    if src is None:
        data=output(["git","cat-file","blob",statement],registry)
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==statement
    else:
        data=output(["git","show","HEAD:./"+src],evidence)
        assert (evidence/src).read_bytes().replace(b"\r\n",b"\n")==data
    target.write_bytes(data)
    obj=file[:-5]+".olean"
    cmd=["lean","-j1","-s","65536","-o",obj,file]
    print("+",*cmd,flush=True)
    proc=subprocess.run(cmd,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (receipt/(module+".log")).write_bytes(proc.stdout)
    log=proc.stdout.decode("utf-8",errors="replace")
    print(log,flush=True)
    print("EXIT",proc.returncode,module,flush=True)
    rows=re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log,re.M)
    ok=proc.returncode==0
    if src is not None:
        ok = ok and "sorryAx" not in log and not re.search(r"declaration uses [`']sorry[`']",log)
        ok = ok and all({a.strip() for a in axioms.split(",") if a.strip()}<=approved for _,axioms in rows)
    if module in expected:
        ok=ok and {k.rsplit(".",1)[-1] for k,_ in rows}==expected[module]
    results[module]={"command":cmd,"exit":proc.returncode,"accepted":bool(ok),"axioms":dict(rows),
        "file_sha256":hashlib.sha256(data).hexdigest(),"log_sha256":hashlib.sha256(proc.stdout).hexdigest()}
    if ok:
        results[module]["olean_sha256"]=hashlib.sha256((build/obj).read_bytes()).hexdigest()
    (receipt/"grade.json").write_text(json.dumps({"commit":head(evidence),"mathlib":mathlib,"version":version,
        "upstream_statement":statement,"modules":results},indent=2)+"\n",encoding="utf-8")
assert all(x["accepted"] for x in results.values())
