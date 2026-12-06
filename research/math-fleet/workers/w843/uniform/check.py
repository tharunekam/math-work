"""Verify the exact kernel command, output and axiom list for the uniform transfer."""
from pathlib import Path
from hashlib import sha256
import json
import os
import re
import subprocess
import sys

root, out = (Path(s).resolve() for s in sys.argv[1:])
out.mkdir(parents=True,exist_ok=True)
env=dict(os.environ)
env["LEAN_PATH"]=os.pathsep.join((str(out),env.get("LEAN_PATH","")))
targets=[
    ("uniform/FactorialUniform","Fleet687.Uniform",["uniform_of_period","primorial_uniform",
        "jacobsthal_le_primorial_period","factorial_uniform","least_is_admissible"]),
    ("quadratic/QuadraticResidual","Fleet687.Quadratic",["residual_iff_eventual","residual_of_little_o"]),
    ("quadratic/PrimeCountBridge","Fleet687.PrimeCount",["covered_lt_window","prime_count_majorant",
        "eventually_log_square","little_o_of_quadratic","residual_of_quadratic"]),
    ("uniform/UniformTransfer","Fleet687.Uniform",["Y_lt_jacobsthalFunction","part_ii_of_970",
        "cover_lt_uniform","Y_lt_uniform","log_square_saving","little_o_of_uniform"]),
    ("uniform/ReleaseModel","OAI",[]),
    ("uniform/ReleaseContract","Fleet687.Uniform",["release_model_iff","canonical_part_ii_of_release"]),
    ("uniform/ResidualFrom970","Fleet687.Uniform",["registered_residual_of_970"]),
]
for stem,namespace,theorems in targets:
    src=root/(stem+".lean")
    data=src.read_bytes()
    if re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide)\b",data):raise ValueError(stem)
    obj=out/(src.stem+".olean")
    cmd=["lean","-j1","-DwarningAsError=true","--root="+str(src.parent),"-o",str(obj),str(src)]
    proc=subprocess.run(cmd,env=env,text=True,capture_output=True)
    print(src.stem,proc.returncode,proc.stdout,proc.stderr,flush=True)
    rec={"source":sha256(data).hexdigest(),"cmd":cmd,"exit":proc.returncode,
        "stdout":proc.stdout,"stderr":proc.stderr,"axioms":{}}
    path=out/(src.stem+".json")
    path.write_text(json.dumps(rec,indent=2)+"\n")
    if proc.returncode or proc.stderr or "sorryAx" in proc.stdout:raise SystemExit(proc.returncode or 1)
    for theorem in theorems:
        name=namespace+"."+theorem
        pat=r"^'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])$"
        matches=re.findall(pat,proc.stdout,re.M)
        if len(matches)!=1:raise ValueError("missing report: "+name)
        axioms={a.strip() for a in matches[0].split(",") if a.strip()}
        if not axioms<={"propext","Classical.choice","Quot.sound"}:raise ValueError("unapproved dependency: "+name)
        rec["axioms"][name]=sorted(axioms)
    rec["olean"]=sha256(obj.read_bytes()).hexdigest()
    path.write_text(json.dumps(rec,indent=2)+"\n")
