"""Find actual new integer intersections and verify square identities on exact Pell fibers."""
import json,sys
from math import isqrt
from conic_divisors import P,root,pell,hval,marks

def run(cap=48):
    pts=pell(10**cap)
    rows=[r for line in (root/'hermite-cubics.jsonl').read_text().splitlines() for r in [json.loads(line)]]
    count=nroots=0;found=[]
    for packet in rows:
        for r in packet['rows']:
            H=list(map(P,r['H']));n=max(p.degree() for p in H)
            for u,v,d,t,s in pts:
                cs=[hval(p,u,v,n) for p in H];p=P(cs);assert p
                for x,mul in p.roots():
                    if x<=0:continue
                    x=int(x);nroots+=1
                    if x in marks(t,s):continue
                    z=(1+x)*(1+(12*t+7)*x)*(1+(12*t*t+19*t+8)*x);y=isqrt(z);assert y*y==z
                    found.append(dict(t=t,s=s,x=x,y=y,nodes=packet['nodes'],signs=r['signs']))
            count+=1
    out=dict(v_max=10**cap,parameters=len(pts),constructions=count,positive_intersections=nroots,new_inputs=found)
    (root/'hermite-sample.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(out)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
