"""Rebuild the exact finite result from the integer certificate and stock Lean 4.33.1.

The source directory's sibling weighted-cover/ supplies the 2 previously accepted generic
dependencies. --canonical also requires the unmodified pinned FC 687 module on LEAN_PATH.
"""
from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess, sys, time
from replay import replay, P

HERE=Path(__file__).resolve().parent
ACCEPTED={'propext','Classical.choice','Quot.sound'}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean',required=True,type=Path)
    ap.add_argument('--out',required=True,type=Path)
    ap.add_argument('--canonical',action='store_true')
    args=ap.parse_args();lean=args.lean.resolve();out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    if 'version 4.33.1,' not in version:raise ValueError(version)
    source=out/'source';source.mkdir(exist_ok=True);resultfile=out/'receipt.json'
    cert=HERE/'weights.json';counts=replay(json.loads(cert.read_bytes()))
    if sha(cert)!='9bf85af3756c39e2761b15ef7f4290339ac8eebf97bca3c0dc442a8ce2b1e6be' or counts['leaves']!=207:raise ValueError('certificate identity')
    for n in ('generate.py','weights.json','replay.py'):shutil.copyfile(HERE/n,source/n)
    subprocess.run([sys.executable,'-B',str(source/'generate.py')],cwd=source,check=True)
    modules=['WeightedCapacity','WeightPacked','Weight79Scoped','Lower79','Parity79']+[
      f'Capacity79_{i}{j}' for i in range(3) for j in range(5)]+['Half79','ExactCovered79']+(['Canonical79'] if args.canonical else [])
    originals={n:HERE/(n+'.lean') for n in modules}
    for n in ('WeightedCapacity','WeightPacked'):
        if not originals[n].exists():originals[n]=HERE.parent/'weighted-cover'/(n+'.lean')
    for n in modules:
        generated=source/'generated'/(n+'.lean')
        if generated.exists():originals[n]=generated
        shutil.copyfile(originals[n],source/(n+'.lean'))
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(filter(None,[str(source),os.environ.get('LEAN_PATH','')])))
    record={'version':version,'formal_conjectures':'9097e2f90e66d2f6244209cb1c07f7120d17ec53','mathlib':'0df444a360eaa60ab8c11dca51a86af692955474','weight_sha256':sha(cert),'integer_replay':counts,'canonical_requested':args.canonical,'modules':[]}
    for n in modules:
        src=source/(n+'.lean');obj=source/(n+'.olean')
        if obj.exists():obj.unlink()
        cmd=[str(lean),'-j1','-DElab.async=false','-DwarningAsError=true','--json','--root='+str(source),'-o',str(obj),str(src)]
        start=time.monotonic();r=subprocess.run(cmd,env=env,cwd=source,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        stdout=r.stdout.decode('utf-8',errors='replace');diags=[json.loads(line) for line in stdout.splitlines() if line.startswith('{')]
        pass_=r.returncode==0 and obj.is_file() and bool(diags)
        for diag in diags:
            data=diag['data']
            if diag['severity']!='information' or 'axioms' not in data:pass_=False;continue
            if 'depends on axioms: [' in data:
                names=set(data.split('depends on axioms: [',1)[1].split(']',1)[0].split(', '))
                if names-ACCEPTED:pass_=False
            elif 'does not depend on any axioms' not in data:pass_=False
        record['modules'].append(dict(name=n,source_sha256=sha(src),object_sha256=sha(obj) if obj.exists() else None,command=cmd,exit=r.returncode,seconds=round(time.monotonic()-start,3),stdout=stdout,accepted=pass_))
        resultfile.write_text(json.dumps(record,indent=2)+'\n');print(n,r.returncode,len(diags),pass_,flush=True)
        if not pass_:raise SystemExit(stdout or r.returncode or 1)
if __name__=='__main__':main()
