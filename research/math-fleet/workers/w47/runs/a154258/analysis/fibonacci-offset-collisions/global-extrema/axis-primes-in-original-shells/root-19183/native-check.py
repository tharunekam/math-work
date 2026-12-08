"""Compile complete ordinary Mathlib lower and upper covering theorems at one exact original prime root."""
import concurrent.futures, hashlib, json, os, re, shutil, subprocess, time
from pathlib import Path
root=Path.cwd(); src=root/'proof'; project=root/'formal'; result=root/'result'; result.mkdir(exist_ok=True)
def git(cwd,*args):return subprocess.check_output(['git',*args],cwd=cwd,text=True).strip()
pin=os.environ['SOURCE_PIN']; assert git(src,'rev-parse','HEAD')==pin
assert git(project,'rev-parse','HEAD')=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
assert git(project/'.lake/packages/mathlib','rev-parse','HEAD')=='0df444a360eaa60ab8c11dca51a86af692955474'
version=subprocess.check_output(['lean','--version'],cwd=project,text=True).strip();assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
paths=[src/'research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/whole-B32-shell-lean/KernelPratt.lean',src/'research/math-fleet/workers/w47/runs/a154258/analysis/fibonacci-offset-collisions/global-extrema/axis-primes-in-original-shells/AxisObstruction.lean',*sorted((src/'research/math-fleet/workers/w47/runs/a154258/analysis/fibonacci-offset-collisions/global-extrema/axis-primes-in-original-shells/root-19183/').glob('*.lean'))]
mods={p.stem:p for p in paths};assert len(mods)==31, sorted(mods)
deps={n:set(re.findall(r'^import (\w+)\s*$',p.read_text(encoding='utf-8'),re.M))&mods.keys() for n,p in mods.items()}
def build(n):
    p=mods[n];s=p.read_text(encoding='utf-8');assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s)
    dest=project/(n+'.lean');shutil.copyfile(p,dest);ole=project/'.lake/build/lib/lean'/(n+'.olean');ole.parent.mkdir(exist_ok=True,parents=True)
    cmd=['lake','env','lean','-DwarningAsError=true','-o',str(ole),dest.name]
    start=time.monotonic();proc=subprocess.run(cmd,cwd=project,capture_output=True,timeout=4500)
    out=proc.stdout.decode('utf-8',errors='replace'); err=proc.stderr.decode('utf-8',errors='replace')
    rec={'module':n,'command':cmd,'toolchain':version,'source_commit':pin,'formal_conjectures':git(project,'rev-parse','HEAD'),'mathlib':git(project/'.lake/packages/mathlib','rev-parse','HEAD'),'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'exit':proc.returncode,'stdout':out,'stderr':err,'seconds':time.monotonic()-start,'run':os.environ['GITHUB_RUN_ID']}
    def record(): (result/(n+'.json')).write_text(json.dumps(rec,indent=2)+'\n',encoding='utf-8')
    record()
    if proc.returncode:raise RuntimeError(n+'\n'+out+'\n'+err)
    for short in re.findall(r'^#print axioms (\w+)\s*$',s,re.M):
        matching=[line for line in out.splitlines() if ('.'+short+"'") in line];assert len(matching)==1,(n,short,out)
        line=matching[0]
        if 'does not depend on any axioms' not in line:
            found=re.search(r'depends on axioms:\s*\[([^\]]*)\]',line);assert found,line
            assert set(found.group(1).replace(' ','').split(',')) <= {'propext','Classical.choice','Quot.sound'},line
    rec['olean_sha256']=hashlib.sha256(ole.read_bytes()).hexdigest();record();print(n,'accepted',flush=True);return n
waiting=set(mods);accepted=set();busy={}
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as executor:
    while waiting or busy:
        for n in sorted(waiting):
            if len(busy)>=2:break
            if deps[n]<=accepted:busy[executor.submit(build,n)]=n;waiting.remove(n)
        assert busy,waiting
        finished,_=concurrent.futures.wait(busy,return_when=concurrent.futures.FIRST_COMPLETED)
        for f in finished: accepted.add(f.result());busy.pop(f)
assert 'TwelveOptimal' in accepted
(result/'complete.json').write_text(json.dumps({'source':pin,'kernel':version,'accepted':sorted(accepted),'theorem':'A154258.TwelvePrimes.exact_minimum_nonaxis_prime_budget','exit':0},indent=2)+'\n',encoding='utf-8')
