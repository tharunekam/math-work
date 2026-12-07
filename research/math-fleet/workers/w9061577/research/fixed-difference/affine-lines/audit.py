"""Exhaust all normalized affine lines in odd coordinates over the primes 5..97."""
from math import isqrt
import json


def audit(bound=97):
    out=dict(bound=bound,primes=0,normalizedLines=0,targets=0,degree=[0,0,0,0],
             solubleTargets=0,obstructedTargets=0,checkedSmooth=True)
    for p in range(5,bound+1):
        if any(p%q==0 for q in range(2,isqrt(p)+1)): continue
        f=[(x**3-x)%p for x in range(p)]
        image=set(f)
        assert image=={f[x] for x in range(p) if (3*x*x-1)%p}
        bits=sum(1<<x for x in image); all_values=(1<<p)-1
        shifts=[((bits<<k)|(bits>>(p-k)))&all_values for k in range(p)]
        for slope in range(p):
            for offset in range(p):
                coeff=[offset**3-offset,3*slope*offset**2-1-slope,
                       3*slope**2*offset,1+slope**3]
                degree=max((i for i in range(1,4) if coeff[i]%p),default=0)
                got=0
                for x in range(p):
                    g=(f[x]+f[(slope*x+offset)%p])%p
                    got|=shifts[g]
                    if got==all_values: break
                cancel=(slope,offset)==(p-1,0)
                assert (degree==0)==cancel
                assert got==(bits if cancel else all_values)
                ok=got.bit_count()
                out['degree'][degree]+=1
                out['normalizedLines']+=1
                out['targets']+=p
                out['solubleTargets']+=ok
                out['obstructedTargets']+=p-ok
        out['primes']+=1
    return out


if __name__=='__main__': print(json.dumps(audit(),indent=2))
