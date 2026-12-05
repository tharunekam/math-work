from fractions import Fraction as Q
from math import isqrt,prod
from pathlib import Path
import json
def main():
    fs=json.load(open('residual-quartics.json'));rows=[]
    for fn in ['residual-small-hits.jsonl','residual-wide-hits.jsonl','residual-reduced-hits.jsonl']:
        if not Path(fn).exists():continue
        for tag,s,t,h in map(json.loads,open(fn)):
            f=fs[tag];abc=f['abc'];a,b,c=abc;e=(-a*b,-a*c,-b*c);ds=f['d'];i=f['omitted'];j=(i+1)%3;k=(i+2)%3
            T,V,W=(u*s*s+v*s*t+w*t*t for u,v,w in f['forms']);assert T!=0
            assert (e[j]-e[k])*T*T+ds[j]*V*V-ds[k]*W*W==0
            y2=ds[i]*(ds[j]*V*V+(e[j]-e[i])*T*T);assert y2==int(h)**2*f['scale']**2
            num=e[j]*T*T+ds[j]*V*V;N=prod(num-r*T*T for r in e);assert N>0 and isqrt(N)**2==N
            rows.append([abc,1,ds,j,V,abs(T),str(num),str(isqrt(N))])
    with open('covering-quartic-points.jsonl','w') as out:
        for r in rows:print(json.dumps(r,separators=(',',':')),file=out)
    print(len(rows),'quartic lifts',sorted({tuple(r[0]) for r in rows}))
if __name__=='__main__':main()
