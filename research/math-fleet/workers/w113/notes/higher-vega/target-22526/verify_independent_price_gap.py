"""Check literal shape, exact expectation identities, and test many complete physical endpoint minima."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
from random import Random
from sympy import Rational as Q, symbols, diff, expand
from verify_full_face_collar import ORIGINAL_SHA, read

BASE=Path(__file__).resolve().parent
SITES=(1,2,3,4,5,6,7,8,9,10,12,14)
OWNER=(3,4,5,8,10)


def check_symbolic():
    a,b,e,R=symbols('a b e R')
    h=Q(1,2)-a;k=Q(1,2)-b;d=h+k
    expr=h*(b-a)-d*h/2+b*k/2+k*k/4+(h+k/2)*R-3*R*R/4
    ub=expand(expr.subs(R,d/2));direct=h*(b-a)+b*k/2
    def equal(x,y):assert expand(x-y)==0
    equal(diff(expr,R).subs(R,d/2),(b-a)/4)
    equal(ub.subs(b,a),a*h/2)
    equal(diff(ub,b).subs(b,a),(1-3*a)/2)
    equal(diff(ub,b,2),-Q(3,8))
    equal(direct.subs(b,a),a*h/2)
    equal(diff(direct,b).subs(b,a),Q(3,4)-2*a)
    equal(diff(direct,b,2),-1)
    equal(expr.subs(b,a),a*h/2-Q(3,4)*(h-R)**2)
    x=symbols('x');equal((a*h/2).subs(a,Q(2,5)-x),Q(1,50)+3*x/20-x*x/2)
    return 9


def endpoint(x,G):
    n=len(x);size=1<<n;total=sum(x)
    sums=[0]*size;cost=[0]*size;nb=[[0]*size for _ in range(n)]
    best=None;vertices=0
    for m in range(size):
        if m:
            bit=m&-m;i=bit.bit_length()-1;prev=m^bit
            sums[m]=sums[prev]+x[i]
            cost[m]=cost[prev]+x[i]*nb[i][prev]
            for j in range(n):nb[j][m]=nb[j][prev]+(x[i] if i in G[j] else 0)
        need=total-2*sums[m]
        if need<0:continue
        for j in range(n):
            if (m>>j)&1 or need>2*x[j]:continue
            # Numerator of unordered energy scaled by 4 times the square of the total.
            e=4*cost[m]+2*need*nb[j][m]
            vertices+=1
            if best is None or e<best:best=e
    assert best is not None
    return F(best,4*total**2),vertices


def main(original, source):
    lit=read(original,ORIGINAL_SHA)['source_rows']
    G=[{j for j,w in enumerate(SITES)if lit[v]>>w&1}for v in SITES]
    shape={v:sorted(w for w in OWNER if lit[v]>>w&1) for v in SITES if v not in OWNER}
    assert shape=={1:[4,5,8],2:[5,8],6:[3,10],7:[3,4,10],9:list(OWNER),12:[3,4,5],14:[8,10]}
    outside=[v for v in SITES if v not in OWNER]
    assert [(v,w)for v in outside for w in outside if v<w and lit[v]>>w&1]==[(1,6),(2,6),(2,7),(12,14)]
    assert not any(lit[v]>>w&1 for v in OWNER for w in OWNER)
    indep=[m for m in range(1<<12)if not any(m>>i&1 and m>>j&1 for i in range(12)for j in G[i])]
    native=json.loads(source.read_bytes())
    assert native['flag']==2 and native['owner']==668 and native['sites']==list(SITES)
    rays=native['extremeRays'];mid=[];top=[]
    for ray in rays:
        a=F(sum(ray[SITES.index(v)]for v in OWNER),sum(ray))
        if a==F(2,5):top.append(ray)
        elif F(3,8)<=a<F(2,5):mid.append(ray)
    rng=Random(48122526)
    explicit=[101,100,1,199,1,100,98,100,1,99,100,100]
    weights=[explicit]
    for n in range(96):
        pts=rng.choices(top,k=10) if n%2 else rng.choices(top,k=6)+rng.choices(mid,k=4)
        weights.append([sum(row[j]for row in pts)for j in range(12)])
    tests=0;strict=0;endpoints=0;positive=0;highest=F(0);example=None
    for W in weights:
        total=sum(W);w={v:F(x,total)for v,x in zip(SITES,W)}
        a=sum(w[v]for v in OWNER);h=F(1,2)-a
        assert all(sum(W[i]for i in range(12)if m>>i&1)<=a*total for m in indep)
        assert F(3,8)<=a<=F(2,5)
        tau=min(h,*(w[v]for v in (2,6,12,14)))
        gain=3*w[4]**2*tau**2/(16*a*a)
        bound=a*h/2-gain
        true,count=endpoint(W,G);assert true<=bound
        endpoints+=count;tests+=1;positive+=all(W);strict+=true<bound;highest=max(highest,gain)
        if W==explicit:
            example=dict(sites=SITES,integer_weights=W,denominator=total,alpha=str(a),tau=str(tau),
                         guaranteed_saving=str(gain),upper=str(bound),true_minimum=str(true))
    return dict(original_sha256=ORIGINAL_SHA,source_flag_sha256=sha256(source.read_bytes()).hexdigest(),
                symbolic_identities=check_symbolic(),physical_independent_sets=len(indep),
                tested_weights=tests,positive_full_weights=positive,full_endpoint_policies_checked=endpoints,
                strictly_under_predicted_bound=strict,largest_guaranteed_saving=str(highest),
                physical_example=example)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--original',type=Path,default=BASE.parent/'vega16-support-certificates.json')
    p.add_argument('--source',type=Path,default=BASE/'sharp-joins-2.json')
    a=p.parse_args();print(json.dumps(main(a.original,a.source),indent=2))
