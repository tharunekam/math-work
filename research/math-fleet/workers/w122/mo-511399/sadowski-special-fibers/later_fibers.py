"""Extend exact integral-input projections along higher specializations with five forced marks."""
from pathlib import Path
from math import prod,isqrt
from functools import cache
import json,sys,subprocess
import fast_project, w10_follow
from special_fiber_rank import gp
@cache
def factors(n):
    rs=subprocess.run([str(gp),'-fq'],input=f'F=factor({n});for(i=1,matsize(F)[1],print(F[i,1]," ",F[i,2]," ",isprime(F[i,1])));\n',text=True,capture_output=True,timeout=120,check=True)
    result={}
    for row in rs.stdout.splitlines():
        p,e,prime=map(int,row.split());assert prime==1;result[p]=e
    assert prod(p**e for p,e in result.items())==n
    return result

def run(seed,index,exponent,budget):
    t,s=seed,{4:27,47:274}[seed]
    for _ in range(index):t,s=1057*t+184*s+736,6072*t+1057*s+4232
    marks=[t,4*t+1,(21*t+13-3*s)//2,(21*t+13+3*s)//2,(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)]
    abc=[1,12*t+7,12*t*t+19*t+8];w10_follow.factors=factors;w10_follow.records=fast_project.fast_records
    w=w10_follow.search(abc,10**exponent,budget)
    if w['status']=='completed':
        known={m for m in marks if m<=10**exponent};result={m for m,y in w['marks']};assert known<=result;w['extras']=sorted(result-known)
    w.update(seed=seed,index=index,t=t,forced=sorted(marks));Path(f'later-fiber-{seed}-{index}-{exponent}.json').write_text(json.dumps(w,separators=(',',':'))+'\n');print(t,w['status'],w['estimatedStreams'],w['classes'],w.get('extras'),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
