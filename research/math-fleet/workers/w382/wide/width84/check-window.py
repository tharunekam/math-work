"""Check the 39-site witness in the original interval semantics and retain its exact Lean receipt."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

here=Path(__file__).resolve().parent
build=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(here.parents[1]/"extrema"))
from check import COMPILER,PIN,audit,kernel

assert (build/"Extrema.olean").is_file()
logic=here.parents[1]/"census/sparse-midpoint/Sparse33Logic.lean"
shutil.copyfile(logic,build/logic.name)
kernel(build,"Sparse33Logic")
version=subprocess.check_output(["lean","+"+PIN,"--version"],text=True).strip()
assert COMPILER in version
exports={"Attainment84":["Erdos142Interval90.Width84Witness.attained"],
         "Maximal84":["Erdos142Interval90.Width84Maximal."+x for x in ["catalogue_size","placement_free","maximal"]],
         "Window84":["Erdos142Interval90.Width84Window."+x for x in
                     ["window_upper","exterior_lower","physical_boundary","reflection_reduction","forty_two_counts","forty_one_counts"]]}
reports={}
for name,public in exports.items():
    src=here/(name+".lean")
    shutil.copyfile(src,build/src.name)
    kernel(build,name)
    ax=audit(build,"Audit"+name,[(name,x) for x in public])
    assert set(ax)==set(public)
    reports[name]={"command":(build/(name+".command")).read_text(),"exit_status":0,"axioms":ax,
                   "source_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),
                   "olean_sha256":hashlib.sha256((build/(name+".olean")).read_bytes()).hexdigest(),
                   "stdout":(build/(name+".log")).read_text()}
proof={"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
       "modules":reports,"lower_bound":39,"maximal_90_site_placements":42}
(build/"attainment84.json").write_text(json.dumps(proof,indent=2)+"\n")
print("W382_WIDTH84_WITNESS "+json.dumps(proof,sort_keys=True))
