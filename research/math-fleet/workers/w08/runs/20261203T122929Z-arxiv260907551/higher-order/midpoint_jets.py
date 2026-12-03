"""Taylor coefficients of geodesic midpoints as formal rooted tensors.

A node K_r[directional arguments](bilinear arguments) denotes D^r K.
Directions and the last two inputs can permute within their own groups.
The variable s is the centered geodesic parameter in [-1/2,1/2].
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import factorial, gcd, lcm

H = ()
def key(t): return repr(t)
def node(ds, us):
    return tuple(sorted(ds,key=key)),tuple(sorted(us,key=key))

def vertices(t):
    return 0 if t==H else 1+sum(vertices(c) for v in t for c in v)

def sym(t):
    if t==H: return 'h'
    d,u=t
    return ('K' if not d else 'D'+str(len(d))+'['+','.join(map(sym,d))+']')+'('+','.join(map(sym,u))+')'

def weight(t):
    if t==H:return ()
    return tuple(sorted([len(t[0])]+[r for u in t for v in u for r in weight(v)]))

def compositions(n,k):
    if k==0:
        if n==0: yield ()
        return
    for i in range(1,n-k+2):
        for tail in compositions(n-i,k-1):yield (i,)+tail

def velocity(p):
    return {(t,j-1):j*c for (t,j),c in p.items() if j}

def solve_bvp(source):
    """Integrate twice and subtract the affine interpolant at the endpoints."""
    out=defaultdict(Q)
    for (t,m),c in source.items():
        j=m+2
        a=c/Q(j*(j-1))
        out[t,j]+=a
        out[t,j%2]-=a/Q(2**(j-j%2))
    return {tag:c for tag,c in out.items() if c}

def coefficients(N=6):
    y={1:{(H,1):Q(1)}}
    for n in range(2,N+1):
        rhs=defaultdict(Q)
        for r in range(n-1):
            for js in compositions(n,r+2):
                polys=[y[m] for m in js[:r]]+[velocity(y[m]) for m in js[r:]]
                for terms in product(*(p.items() for p in polys)):
                    ts=[t for ((t,j),c) in terms]
                    j=sum(i for ((_,i),c) in terms)
                    c=-Q(1,factorial(r))
                    for _,a in terms: c*=a
                    rhs[node(ts[:r],ts[r:]),j]+=c
        y[n]=solve_bvp(rhs)
    return y

def dual_coefficient(y,n):
    return {t:2*c for (t,j),c in y[n].items() if j==0 and vertices(t)%2==0}

def tensor_derivative(t,w=H):
    out=defaultdict(int)
    if t!=H:
        d,u=t
        out[node((*d,w),u)]+=1
        for axis, vals in enumerate((d,u)):
            for i,v in enumerate(vals):
                for child,k in tensor_derivative(v,w).items():
                    args=list(vals);args[i]=child
                    tx=node(args,u) if axis==0 else node(d,args)
                    out[tx]+=k
    return out

def derivative(v,w=H):
    out=defaultdict(Q)
    for t,c in v.items():
        for u,d in tensor_derivative(t,w).items():out[u]+=c*d
    return dict(out)

if __name__=='__main__':
    from pathlib import Path
    import json
    y=coefficients()
    q4=dual_coefficient(y,4)
    q6=dual_coefficient(y,6)
    q= node((),(H,H)); dh=node((H,),(H,H))
    E={node((),(H,dh)):2,node((q,),(H,H)):5,node((H,),(H,q)):-4}
    assert q4=={t:Q(c,192) for t,c in E.items()}
    d2=derivative(derivative(E))
    common=lcm(*(c.denominator for c in q6.values()))
    vals=[dict(profile=weight(t),tree=sym(t),coefficient=int(c*common),DhhE=int(d2.get(t,0))) for t,c in q6.items()]
    vals.sort(key=lambda v:(v['profile'],v['tree']))
    report=dict(normalization=common,order4='E/192',terms=vals)
    p=Path(__file__).with_name('sixth-order-coefficients.json')
    p.write_text(json.dumps(report,indent=2)+'\n')
    print('scale',common,'terms',len(vals))
    for a in vals:
        if len(a['profile'])==2:print(a)
