"""Second exact check. Uses ordinary rational arithmetic, radical signs and a factored sextic."""
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from itertools import product
from math import gcd,isqrt,prod
from pathlib import Path
import json
d=Path(__file__).resolve().parent
def read(name):return [json.loads(row) for row in (d/name).read_text().splitlines()]
def value(c,t):return sum(k*t**j for j,k in enumerate(c))
def sgn(x):return (x>0)-(x<0)
def realroots(c):
    a,b,e=c[2],c[1],c[0]
    if not a:return [('Q',-Q(e,b))] if b else []
    if a<0:a,b,e=-a,-b,-e
    g=gcd(a,gcd(b,e));a//=g;b//=g;e//=g;delta=b*b-4*a*e
    if delta<0:return []
    z=isqrt(delta)
    if z*z==delta:return sorted({('Q',Q(-b+i*z,2*a)) for i in [1,-1]})
    return [('radical',a,b,e,i) for i in [1,-1]]
def compare(r,t): # exact sign(root-t)
    if r[0]=='Q':return sgn(r[1]-t)
    _,a,b,e,i=r;D=b*b-4*a*e;k=2*a*t+b
    if i==1:return 1 if k<0 else sgn(D-k*k)
    return -1 if k>0 else sgn(k*k-D)
def square(x):return x>=0 and isqrt(x)**2==x
forms=read('forms.jsonl');cells=read('large-cells.jsonl');nonzero=read('nonzero.jsonl')
summary=json.loads((d/'summary.json').read_text());expected={(tuple(r['form']),r['a'],r['s']):r['result'] for r in nonzero}
a0=json.loads((d.parent/'published/table.json').read_text());M=summary['slope_bound']
stats=Counter();known=set()
for f,data in zip(forms,cells,strict=True):
    assert f['index']==data['form'];i,j=f['index'];xs,ys=f['xs'],f['ys'];h,H=f['h'],f['H']
    abc=a,b,c=f['abc'];assert abc==a0[i]['abc']
    g=[1,a+b+c,a*b+b*c+c*a,a*b*c];h0,h1=h
    B=list(zip(g,[2*v for v in H],[h0**2,2*h0*h1,h1**2,0]))
    w=[Q(1,prod(x-z for z in xs if z!=x)) for x in xs];assert len(set(xs))==5
    assert sum(Q(y)*value(h,x)*q for x,y,q in zip(xs,ys,w))==0
    assert any(sum(y*x**p*q for x,y,q in zip(xs,ys,w)) for p in (0,1))
    assert all(value(H,x)==value(h,x)*y for x,y in zip(xs,ys))
    G=list(B)+[tuple(k*A-M**(3-z)*V for A,V in zip(B[-1],B[z])) for z,k in enumerate([1,3,3])]
    roots=set(r for p in G for r in realroots(p))
    brackets=[(Q(s),Q(t)) for s,t in data['intervals']]
    assert len(brackets)==len(roots)
    for l,r in brackets:assert sum(compare(rr,l)>=0 and compare(rr,r)<=0 for rr in roots)==1
    for rr in roots:assert sum(compare(rr,l)>=0 and compare(rr,r)<=0 for l,r in brackets)==1
    assert all(p[1]<q[0] for p,q in zip(brackets,brackets[1:]))
    samples=[brackets[0][0]-1]+[(aa[1]+bb[0])/2 for aa,bb in zip(brackets,brackets[1:])]+[brackets[-1][1]+1]
    for s,k in zip(samples,data['first_nonpositive_per_cell'],strict=True):assert value(G[k],s)<=0
    stats['certified_sign_cells']+=len(samples)
    L0,L1=f['discriminant_quotient'];assert L1==H[3]**2
    # Equality of two degree-at-most-six discriminant forms follows from seven samples.
    for v in [0,1,2,3,4,5,6]:
        assert value(H,v)**2-value(g,v)*value(h,v)**2==(L0+L1*v)*prod(v-x for x in xs)
    for a in range(1,M+1):
        ds=(L1-a*L0)*prod(1+a*x for x in xs)
        if not square(ds):continue
        A=a*(a*h0-h1)**2;Z=prod(a-b for b in abc)
        N=H[0]*a**3-H[1]*a**2+H[2]*a-H[3]
        if A:
            vals={Q(-N+eps*isqrt(ds),A) for eps in [1,-1]}
        elif N:vals={-Q(Z,2*N)}
        else:assert Z;continue
        for s in vals:
            vs=[value(q,s) for q in B]
            assert value(vs,-Q(1,a))==0
            if not s:
                known.add(tuple(abc));stats['recovered_undeformed']+=1;continue
            result=expected.pop((tuple(f['index']),a,str(s)))
            if result=='origin_failure':
                v=vs[0];assert v<=0 or not (square(v.numerator) and square(v.denominator))
            else:
                assert result=='nonintegral_symmetric_coefficients'
                v=vs[0]; assert v>0 and square(v.numerator) and square(v.denominator)
                assert any((w/v).denominator!=1 for w in vs[1:])
            stats[result]+=1
assert not expected and len(known)==len(a0)==12 and len(forms)==len(cells)==192
assert set(known)=={tuple(m['abc']) for m in summary['models']}
for row in summary['models']:
    for marks in row['mark_sets']:
        assert len(marks)==5 and len({x for x,y in marks})==5
        assert all(prod(1+a*x for a in row['abc'])==y*y and y>0 for x,y in marks)
stats.update(forms=len(forms),slope_tests=len(forms)*M,published_models=len(known))
(d/'audit.json').write_text(json.dumps(stats,indent=2)+'\n');print(stats)
