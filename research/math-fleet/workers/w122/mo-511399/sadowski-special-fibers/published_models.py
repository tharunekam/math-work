"""Compute marks and rank certificates for four further published five-input examples."""
from pathlib import Path
import json, math, subprocess, sys
from fractions import Fraction
import fast_project
import w10_follow
from special_fiber_rank import gp

def run(abc):
    a,b,c=abc
    name="-".join(map(str,abc))
    w10_follow.records=fast_project.fast_records
    scan=w10_follow.search(abc,10**1400,10**7)
    assert scan["status"]=="completed"
    Path("published-projection-"+name+".json").write_text(json.dumps(scan,separators=(",",":"))+"\n")
    print(abc,"marks",scan["marks"],flush=True)
    A=a*b*c
    rs=[a*b,a*c,b*c]
    d=sum(rs);e=sum(rs[i]*rs[j] for i,j in [(0,1),(0,2),(1,2)]);f=math.prod(rs)
    points=[[A*x,A*y] for x,y in [(0,1)]+scan["marks"]]
    script=f'default(parisizemax,420000000);\nE=ellinit([0,{d},0,{e},{f}]);P={points};r=ellrank(E,2,P);print(r[1]," ",r[2]," ",r[3]);for(i=1,#r[4],print(r[4][i][1]," ",r[4][i][2]));quit();\n'
    result=subprocess.run([str(gp),'-fq'],input=script,text=True,capture_output=True,timeout=240)
    out=result.stdout.splitlines()
    if not out: raise RuntimeError(result.stderr)
    lower,upper,defect=map(int,out[0].split())
    basis=[]
    for item in out[1:]:
        x,y=map(Fraction,item.split());assert y*y==math.prod(x+r for r in rs);basis.append([str(x),str(y)])
    row=dict(abc=abc,lower=lower,upper=upper,cassels_defect=defect,rank=upper,reduced=basis,pari_stderr=result.stderr.strip())
    Path('published-rank-'+name+'.json').write_text(json.dumps(row,indent=2)+'\n')
    print(abc,"rank",lower,upper,"basis",len(basis),flush=True)

if __name__=="__main__":
    run(list(map(int,sys.argv[1:])))
