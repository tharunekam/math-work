"""Rebuild original 90-position CNFs for all twelve maximal first-residue profiles."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import os
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'search'))
from annotate_cnf import build,dimacs

def profiles():
    result=[]
    for subset in combinations(range(23),14):
        m=sum(1<<i for i in subset)
        if not any(m&(m>>d)&(m>>(2*d))&(m>>(3*d)) for d in range(1,8)):
            result.append(m)
    assert len(result)==12
    return sorted(result)

def formula(m):
    tags,base=build(90,41,[])
    rows=[r for r in base if r[0][0]!='progression']
    yes={4*i for i in range(23) if m>>i&1}
    no=set(range(0,90,4))-yes
    witnesses={1<<i:('emptySite',i) for i in sorted(no)}
    for d in range(1,30):
        for a in range(90-3*d):
            points={a+j*d for j in range(4)}
            if not points.isdisjoint(no):continue
            mask=sum(1<<i for i in points-yes)
            assert mask
            witnesses.setdefault(mask,('progression',a,d))
    for mask,reason in sorted(witnesses.items()):
        if reason[0]=='emptySite':assert reason[1] in no and mask>>reason[1]&1
        else:
            _,a,d=reason
            assert d>0 and a+3*d<90 and all(a+j*d in yes or mask>>(a+j*d)&1 for j in range(4))
        rows.append((('excluded',mask),[-(i+1) for i in range(90) if mask>>i&1]))
    return tags,rows,witnesses

def filehash(path):
    h=sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda:f.read(1<<20),b''):h.update(chunk)
    return h.hexdigest()

def prove(args):
    m,solver,checker,out=args
    tags,rows,witnesses=formula(m)
    with TemporaryDirectory(dir=out) as tmp:
        temp=Path(tmp);cnf=temp/'original.cnf';cnf.write_bytes(dimacs(tags,rows))
        raw=temp/'positive.lrat'
        cmd=[str(solver),'--plain','--lrat','--no-binary','-q',str(cnf),str(raw)]
        sol=subprocess.run(cmd,capture_output=True,text=True,timeout=1800)
        assert sol.returncode==20 and 's UNSATISFIABLE' in sol.stdout
        check=[str(checker),str(cnf),str(raw)]
        verdict=subprocess.run(check,capture_output=True,text=True,timeout=1800)
        assert verdict.returncode==0 and 'VERIFIED' in verdict.stdout
        compressed=out/f'{m}.lrat.gz'
        with compressed.open('wb') as dst, gzip.GzipFile(fileobj=dst,mode='wb',filename='',mtime=0,compresslevel=5) as target, raw.open('rb') as origin:
            shutil.copyfileobj(origin,target,length=1<<20)
        result=dict(profile=m,formula_sha256=filehash(cnf),variables=len(tags),clauses=len(rows),
                    original_obstructions=len(witnesses),sizes=sorted(Counter(x.bit_count() for x in witnesses).items()),
                    raw_lrat_bytes=raw.stat().st_size,raw_lrat_sha256=filehash(raw),
                    compressed_bytes=compressed.stat().st_size,compressed_sha256=filehash(compressed),
                    solver=cmd,solver_exit=sol.returncode,solver_stdout=sol.stdout,
                    independent_checker=check,checker_exit=verdict.returncode,checker_stdout=verdict.stdout)
        if m==7452855:
            assert result['raw_lrat_sha256']=='927a3af3221cd9537cc2d3d3e8e9b1b33a28e89bc402be7556a3964d28e0f39d'
    (out/f'{m}.json').write_text(json.dumps(result,indent=2)+'\n')
    print(m,result['raw_lrat_bytes'],result['raw_lrat_sha256'],flush=True)
    return result

def main(solver,checker,out):
    out.mkdir(exist_ok=True,parents=True)
    masks=profiles()
    declared='def targets : List Nat := ['+','.join(map(str,masks))+']'
    assert declared in (HERE/'QuarterCatalogue.lean').read_text()
    with ProcessPoolExecutor(2) as pool:received=list(pool.map(prove,[(m,solver,checker,out) for m in masks]))
    assert [r['profile'] for r in received]==masks
    summary=dict(worker=os.environ['GITHUB_SHA'],profiles=masks,original_range=[0,89],fixed_residue=0,
                 modulus=4,residue_population=14,total_rejected=41,raw_lrat_bytes=sum(r['raw_lrat_bytes'] for r in received),
                 compressed_bytes=sum(r['compressed_bytes'] for r in received),checks=len(received),
                 solver_commit='3ff42f04384489916f017acd6d5e7cbfa7257be7',checker_commit='2e3b2dc0ecf938addbd779d42877b6ed69d9a985',
                 lean_replay='pending',records=received)
    (out/'receipt.json').write_text(json.dumps(summary,indent=2)+'\n')
if __name__=='__main__':main(*(Path(a).resolve() for a in sys.argv[1:]))
