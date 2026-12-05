"""Independently sum on the monic curve and certify integral specializations by Laurent expansion and Bernstein bounds."""
from functools import lru_cache
from math import isqrt,lcm
from fractions import Fraction
from itertools import product
import json,sys
from flint import fmpq
from check_higher import P,Q,G,root,stable,strip,qvalue
from check_conic import pell_two_steps,assert_chart,hom
from conic_sections import Rat
from pell_group_sections import chart,marks_x,marks_y,A,B,C,b,c,equal,group,torsion,add

def value(q,z):return qvalue(q.n,z)/qvalue(q.d,z)
def minus(Pt):return None if Pt is None else (Pt[0],-Pt[1])
roots=[-b,-c,-A]
M=-sum(roots,start=Rat(0));N=roots[0]*roots[1]+roots[0]*roots[2]+roots[1]*roots[2]
def monic_sum(p,q):
    if p is None:return q
    if q is None:return p
    u,v=p;w,z=q
    if equal(u,w):
        if equal(v,-z):return None
        m=(3*u*u+2*M*u+N)/(2*v)
    else:m=(v-z)/(u-w)
    h=m*m-M-w-u
    return h,(w-h)*m-z
basis=[(A*marks_x[j],A*marks_y[j]) for j in (0,3,4)]
@lru_cache(maxsize=None)
def multiple(j,n):
    if n==0:return None
    if n<0:return minus(multiple(j,-n))
    half=multiple(j,n//2);doubled=monic_sum(half,half)
    return monic_sum(doubled,basis[j]) if n%2 else doubled
@lru_cache(maxsize=100)
def free(i,j,k):
    return monic_sum(monic_sum(multiple(0,i),multiple(1,j)),multiple(2,k))
def coordinate(word):
    p=free(*word[:3]);t=word[3]
    if not t:return p[0]/A if p is not None else None
    idx=(2,1,0)[t-1];e=roots[idx]
    if p is None:return e/A
    z=p[0]
    if equal(z,e):return None
    rs=[v for i,v in enumerate(roots) if i!=idx]
    return (e+(e-rs[0])*(e-rs[1])/(z-e))/A

@lru_cache(maxsize=100)
def points(exponent):return pell_two_steps(1<<exponent)

def bounds(x):
    # Compute Laurent terms successively at the two conjugate points over g.
    q=Rat(x);scale=1;h=0
    while q.d%G==0:
        g=G;j=1
        while q.d%(g*G)==0:g*=G;j+=1
        common,inv,_=Q(q.d//g).xgcd(Q(G));assert common==1
        coeff=(Q(q.n)*inv)%Q(G);assert coeff and coeff.degree()<2
        denom=int(coeff.denom())
        scale=lcm(scale,denom*32**j);h=max(h,j)
        q=q-Rat(coeff.numer(),denom*g)
    q=scale*q;assert q.n*q.d.derivative()!=q.d*q.n.derivative()
    # At the rational sample, determine the adjacent integers directly. Then verify
    # strict containment in that open unit interval for the entire left-hand tail.
    k=4
    while True:
        v=1<<k;u=isqrt(33*v*v);z=fmpq(2*u-1,2*v)
        if qvalue(q.d,z):
            w=value(q,z);floor=int(w.p)//int(w.q)
            guards=[q.d,q.n-floor*q.d,q.n-(floor+1)*q.d]
            if floor<w<floor+1 and all(stable(strip(p),k) for p in guards):break
        k*=2
    cutoff=isqrt(7*v)+1
    return cutoff,h
def run(R,first=None):
    assert_chart(chart)
    captured={tuple(r['word']):r for r in map(json.loads,(root/'pell-group-specializations.jsonl').read_text().splitlines())}
    seen=0;specialized=0;maxdeg=0;found=[];trivial=0;maxB=0
    for i,j,k in product(range(-R,R+1),repeat=3):
        if first is not None and i!=first:continue
        if sum(map(abs,(i,j,k)))>R or next((a for a in (i,j,k) if a),1)<0:continue
        for t in range(4):
            word=i,j,k,t;x=coordinate(word);r=captured[word];seen+=1
            if x is None:assert r['method']=='identity';trivial+=1;continue
            # Identical original x from the nonmonic chord law, nonbinary repeated sums,
            # and ordinary group addition for every torsion translate.
            other=add(group(i,j,k),torsion[t]);assert other is not None and equal(x,other[0])
            if r['method']=='known':
                marked=marks_x+[p[0] for p in torsion[1:]]
                assert equal(x,marked[r['mark']]);trivial+=1;continue
            Bnd,h=bounds(x);assert h==r['order'];maxB=max(maxB,Bnd)
            n=max(x.n.degree(),x.d.degree());maxdeg=max(maxdeg,n)
            for u,v,delta,t0,s in points(Bnd.bit_length()):
                if v>Bnd:continue
                specialized+=1
                num=hom(x.n,u,v,n);den=hom(x.d,u,v,n)
                if den and num%den==0 and num//den>0:
                    val=num//den;found.append((word,t0,val))
    assert not found
    result=dict(radius=R,signed_orbits=seen,known_or_identity=trivial,independent_finite_specializations=specialized,largest_abscissa_degree=maxdeg,largest_denominator_cutoff=maxB,new_positive_inputs=found)
    label=f'group-independent-radius-{R}' if first is None else f'group-independent-radius-{R}-part-{first}'
    (root/f'{label}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(result,flush=True)
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 5,int(sys.argv[2]) if len(sys.argv)>2 else None)
