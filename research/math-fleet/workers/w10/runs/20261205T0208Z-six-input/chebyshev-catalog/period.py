"""Check all exponents modulo a common period against independent prime-power square obstructions."""
import json
from math import gcd
from pathlib import Path
from sympy import primerange
here=Path(__file__).resolve().parent
bound=720720

def constraint(a,b,c,z,p,k):
    den=4*a*b; v=1
    while den%p==0:den//=p;v*=p
    mod=p**k; ext=mod*v; inv=pow(den,-1,mod)
    sq={v*v%mod for v in range(mod)}
    u,w=2%ext,z%ext;init=u,w
    good=[];t=0
    while True:
        r=((b-a)*u*u-4*b)%ext
        if r%v==0:
            x=r//v*inv%mod
            if (a*x+1)*(b*x+1)*(c*x+1)%mod in sq:good.append(t)
        t+=1;u,w=w,(z*w-u)%ext
        if (u,w)==init:break
    d=gcd(t,bound)
    return t,d,{x%d for x in good}
def main():
    source=json.loads((here/'results.json').read_text())
    pairs=[(int(p),1) for p in primerange(2,600)]
    pairs=[(2,4),(3,2),(5,2),(7,2),(11,2)]+pairs+[(2,6),(3,4),(5,3),(7,3)]
    out=[]
    for arow in source['rows']:
        if arow['result']!='direct_m1_to_64':continue
        a,b,c=arow['abc'];z=int(arow['z'])
        left=None;steps=[]
        for p,k in pairs:
            cyc,d,allowed=constraint(a,b,c,z,p,k)
            if len(allowed)==d:continue
            if left is None:left=list(range(bound))
            nxt=[m for m in left if m%d in allowed]
            if len(nxt)<len(left):
                steps.append(dict(p=p,k=k,period=cyc,projected_period=d,
                                 previous=len(left),remaining=len(nxt)))
                left=nxt
            if not left:break
        out.append(dict(abc=[a,b,c],anchor=arow['anchor'],all_degrees_excluded=left==[],
                        period=bound,possible_exponent_classes=bound if left is None else len(left),steps=steps))
    print(json.dumps(out,separators=(',',':')))
if __name__=='__main__':main()
