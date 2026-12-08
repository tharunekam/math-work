"""Compile the complete 355-row finite arithmetic theorem in the pinned Lean kernel."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json
import os
import shutil
import subprocess
import time

root=Path.cwd()
formal=root/"formal"
proofs=root/"proofs"
src=proofs/"research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/complete-lean-B32-tables"
result=root/"results"
obj=formal/".lake/build/lib/lean"
obj.mkdir(exist_ok=True,parents=True)
def git(directory,*args):
    return subprocess.check_output(["git","-C",str(directory),*args],text=True).strip()
def save(name,value):
    (result/name).write_text(json.dumps(value,indent=2)+"\n",encoding="utf-8")
assert git(proofs,"rev-parse","HEAD")=="de636c15876f5d949a2869709093b01acfdff3d3"
assert git(proofs,"rev-parse","HEAD:"+str(src.relative_to(proofs)))=="7bac654522d30d1f95fd9ee64b77063c63b70982"
assert git(formal,"rev-parse","HEAD")=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert git(formal/".lake/packages/mathlib","rev-parse","HEAD")=="0df444a360eaa60ab8c11dca51a86af692955474"
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
rows=["Shell32Row"+str(k).zfill(3) for k in range(355)]
modules=["FiniteShell","Shell32Numbers",*rows,"Shell32Arithmetic"]
base_path="HEAD:"+src.relative_to(proofs).as_posix()+"/"
for mod in modules:
    filename=mod+".lean"
    assert git(proofs,"hash-object",str(src/filename))==git(proofs,"rev-parse",base_path+filename)
    shutil.copyfile(src/filename,formal/filename)
save("platform.json",{"source":git(proofs,"rev-parse","HEAD"),"tree":"7bac654522d30d1f95fd9ee64b77063c63b70982","formal":git(formal,"rev-parse","HEAD"),"mathlib":git(formal/".lake/packages/mathlib","rev-parse","HEAD"),"lean":version,"github_run":os.environ["GITHUB_RUN_ID"]})
def run(file,argv,label):
    before=time.monotonic()
    p=subprocess.run(argv,cwd=formal,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=3600)
    output=p.stdout.decode("utf-8",errors="replace")
    save(label+".json",{"file":file.name,"sha256":sha256(file.read_bytes()).hexdigest(),"argv":list(map(str,argv)),"cwd":str(formal),"stdout_and_stderr":output,"exit":p.returncode,"seconds":time.monotonic()-before})
    if p.returncode: print(label,output,flush=True);raise RuntimeError(label)
    return output
def check(mod):
    f=formal/(mod+".lean")
    dest=obj/(mod+".olean")
    run(f,["lake","env","lean","-DwarningAsError=true","-o",str(dest),f.name],mod)
    assert dest.is_file()
    print("compiled",mod,flush=True)
def audit(mod,decl):
    file=formal/(mod+"AxiomAudit.lean")
    file.write_text("import "+mod+"\n#print axioms "+decl+"\n")
    report=run(file,["lake","env","lean","-DwarningAsError=true",file.name],mod+"-axioms")
    import re
    hits=re.search(r"depends on axioms:\s*\[([^\]]*)\]",report)
    if hits:
        axioms={n.strip() for n in hits.group(1).split(",") if n.strip()}
        assert axioms<={"propext","Classical.choice","Quot.sound"},(decl,axioms)
    else: assert "does not depend on any axioms" in report,report
for mod,decl in [("FiniteShell","A154258.FiniteShell.complete_shell"),("Shell32Numbers","A154258.Shell32Table.correct_fibonacci")]:
    check(mod);audit(mod,decl)
with ThreadPoolExecutor(max_workers=2) as pool:
    list(pool.map(check,rows))
check("Shell32Arithmetic")
audit("Shell32Arithmetic","A154258.Shell32Table.all_inputs_of_primes")
save("complete.json",{"original_pairs":55514,"distinct_offsets":55279,"row_modules":355,"checked_modules":len(modules),"conditional_on_all_palette_primes":True,"exit":0})
