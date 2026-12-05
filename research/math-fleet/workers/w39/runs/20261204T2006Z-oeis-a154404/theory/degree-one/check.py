"""Run ordinary Lean, retaining independent compiler diagnostics and named axiom audits."""
import concurrent.futures, json, os, re, shutil, subprocess, sys
from pathlib import Path

packet, local, out=map(lambda arg:Path(arg).resolve(),sys.argv[1:4])
out.mkdir(parents=True,exist_ok=True)
env=dict(os.environ,LEAN_PATH=str(Path.cwd())+os.pathsep+os.environ.get("LEAN_PATH",""))
names={
 "DedekindLocal":["W39.DedekindLocal.summable_remainder"],
 "EulerProduct":["Chebotarev.dedekindZeta_eq_tprod_primeIdeal"],
 "DegreeOneTransport":["W39.DegreeOne.ideal_above_rational_prime","W39.DegreeOne.ideal_reciprocals_summable_of_degree_one"],
 "DegreeOneBounds":["W39.DegreeOne.euler_products_bounded","W39.DegreeOne.dedekindZeta_not_bounded"],
 "DegreeOneDivergence":["W39.DegreeOne.degree_one_prime_reciprocals_diverge"]}

def check(module):
    src=(local if module=="DedekindLocal" else packet)/(module+".lean")
    shutil.copyfile(src,module+".lean")
    p=subprocess.run(["timeout","--kill-after=8s","230s","lean","-o",module+".olean",module+".lean"],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/(module+".log")).write_bytes(p.stdout)
    raw=p.stdout.decode(errors="replace")
    print("STAGE",module,p.returncode,flush=True)
    if p.returncode:
        print(raw[-47000:],flush=True)
        return False
    audit={}
    for name in names[module]:
        dep=re.findall("'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",raw)
        free=raw.count("'"+name+"' does not depend on any axioms")
        assert len(dep)+free==1,(module,name,dep,free)
        axioms=[s.strip() for s in dep[0].split(",") if s.strip()] if dep else []
        assert set(axioms)<={"propext","Classical.choice","Quot.sound"},(name,axioms)
        audit[name]=axioms
    (out/(module+".json")).write_text(json.dumps(audit,indent=2)+"\n")
    print(module,audit,flush=True)
    return True

with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    imported=pool.submit(check,"EulerProduct")
    companions=check("DedekindLocal") and check("DegreeOneTransport") and check("DegreeOneBounds")
    imported_ok=imported.result()
if not (imported_ok and companions and check("DegreeOneDivergence")): sys.exit(1)
