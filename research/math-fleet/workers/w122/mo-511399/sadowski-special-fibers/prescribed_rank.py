"""Certify rank bounds and independent points on the remaining prescribed-input curves."""
from pathlib import Path
from math import isqrt,prod
from fractions import Fraction
import json, subprocess, sys
from special_fiber_rank import gp
from census_height import verified_model
root=Path(__file__).resolve().parent

def compute(abc, inputs, effort):
    a,b,c=abc; A=a*b*c; roots=[a*b,a*c,b*c];d=sum(roots);e=roots[0]*roots[1]+roots[1]*roots[2]+roots[0]*roots[2];f=prod(roots)
    points=[[0,A]]
    for x in inputs:
        y2=prod(1+x*s for s in abc);y=isqrt(y2);assert y*y==y2;points.append([A*x,A*y])
    script=f'E=ellinit([0,{d},0,{e},{f}]);r=ellrank(E,{effort},{points});print(r[1]," ",r[2]," ",r[3]);for(i=1,#r[4],print(r[4][i][1]," ",r[4][i][2]));quit();\n'
    result=subprocess.run([str(gp),'-fq','-s','96000000'],input=script,text=True,capture_output=True,timeout=140)
    if result.returncode or result.stderr.strip():raise ValueError('PARI: '+result.stderr[:250])
    L=result.stdout.splitlines();lower,upper,defect=map(int,L[0].split());basis=[]
    for s in L[1:]:
        x,y=map(Fraction,s.split()); assert y*y==prod(x+r for r in roots);basis.append([str(x),str(y)])
    row=dict(abc=list(abc),rank=upper,lower=lower,upper=upper,cassels_defect=defect,reduced=basis)
    if len(basis)==lower==upper:
        try:row['height']=verified_model(row, max_rank=7)
        except (ValueError,AssertionError):row['height']=None
    return row

def main(part,parts,effort=0):
    old={tuple(r['abc']) for r in json.loads((root/'census-height-inputs.json').read_text())}
    rows=[(tuple(a),x) for a,x in map(json.loads,(root.parent/'prescribed'/'screen.jsonl').read_text().splitlines()) if tuple(a) not in old]
    assert len(rows)==397
    rows.sort(key=lambda r:(-len(r[1]),r[0]));file=root/f'prescribed-rank-{effort}-{part}.jsonl';done=set()
    if file.exists():done={tuple(json.loads(s)['abc']) for s in file.read_text().splitlines()}
    with file.open('a',buffering=1) as out:
        for a,x in rows[part::parts]:
            if a in done:continue
            try:record=compute(a,x,effort)
            except (ValueError,subprocess.TimeoutExpired) as exc:record=dict(abc=a,error=str(exc)[:200])
            print(json.dumps(record,default=int,separators=(',',':')),file=out,flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
