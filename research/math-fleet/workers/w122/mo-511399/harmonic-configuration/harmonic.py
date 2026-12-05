"""Enumerate every primitive harmonic slope triple at bounded minimum coefficient."""
from math import gcd
from pathlib import Path
import json,sys

def slopes(bound):
    for p in range(2,bound+1):
        for gap in range(1,min(p-1,2*bound//p)+1):
            q=p-gap
            if gcd(p,q)!=1:continue
            g=gcd(p-q,p+q)
            a,b,c=p*(p-q)//g,(p*p-q*q)//g,p*(p+q)//g
            if a>bound:continue
            assert 0<a<b<c and 2*a*c==b*(a+c) and gcd(a,b,c)==1
            yield a,b,c
if __name__=='__main__':
    bound=int(sys.argv[1]);models=sorted(slopes(bound));assert len(models)==len(set(models))
    control={}
    for a in range(1,min(bound,100)+1):
        for b in range(a+1,2*a):
            c,rem=divmod(a*b,2*a-b)
            if rem==0 and gcd(a,b,c)==1:control[a,b,c]=True
    assert set(control)=={abc for abc in models if abc[0]<=100}
    Path(sys.argv[2]).write_text(''.join(json.dumps([v,None,[]],separators=(',',':'))+'\n' for v in models));print('Amax',bound,'triples',len(models),'maxc',max(c for a,b,c in models),flush=True)
