"""Classify the regular short-model coordinates in the complete height-bounded coefficient box."""
from itertools import product
from math import isqrt,lcm
from functools import lru_cache
from flint import fmpq_mat,fmpq
from conic_sections import P,Q,Rat,root
from conic_divisors import g0,marks
from conic_runge import div_order
from pell_group_sections import A,B,add,group,torsion,integral_tail
import json
G=Q(g0);T=P([13,-4,-1]);S=2*g0+P([0,1])*(T+g0)
@lru_cache(maxsize=None)
def inverse(h):
    basis=[T**j*g0**(h-j) for j in range(h+1)]+[S*T**j*g0**(h-j-1) for j in range(h)]
    return fmpq_mat([[p[i] for p in basis] for i in range(2*h+1)]).inv()
def describe(x):
    h=div_order(x.d);den=x.d//(g0**h)
    if den.degree()>0 or x.n.degree()>2*h:return None
    rhs=Q(x.n)/int(den[0]);vec=inverse(h)*fmpq_mat([[rhs[i]] for i in range(2*h+1)])
    cs=[vec[j,0] for j in range(2*h+1)];D=lcm(*(int(q.q) for q in cs))
    n=[int(c*D) for c in cs];a,b=n[:h+1],n[h+1:]
    test=sum((T**j*g0**(h-j)*v for j,v in enumerate(a)),start=P())+sum((S*T**j*g0**(h-j-1)*v for j,v in enumerate(b)),start=P())
    assert test*int(den[0])==D*x.n
    return dict(t_polynomial=a,s_coefficient=b,denominator=D)
def run():
    arr=[]
    for i,j,k in product(range(-3,4),range(-2,3),range(-2,3)):
        if next((a for a in (i,j,k) if a),1)<0:continue
        for e in range(4):
            p=add(group(i,j,k),torsion[e])
            if p is None:continue
            res=describe(9*A*p[0]+3*B)
            if res:arr.append(dict(word=[i,j,k,e],**res))
    # At s>2000 the reciprocal Pell unit yields a smaller positive solution.
    assert 1057**2-33*184**2==1 and (33*2000**2-32)*1057**2>(33*184*2000)**2
    seeds=[]
    for s0 in range(1,2001):
        n=33*s0*s0-32;u=isqrt(n)
        if u*u==n and u>23 and u%33==23:seeds.append(((u-23)//33,s0))
    assert seeds==[(4,27),(47,274)]
    assert 1057%8==1 and all(a%8==0 for a in (184,736,6072,4232))
    for row in arr:
        D=row['denominator'];a=row['t_polynomial'];b=row['s_coefficient']
        assert 8%D==0
        row['integral_orbits']=[t for t,s in seeds if (sum(v*t**j for j,v in enumerate(a))+s*sum(v*t**j for j,v in enumerate(b)))%D==0]
    (root/'regular-short-sections.json').write_text(json.dumps(arr,separators=(',',':'))+'\n')
    print(len(arr),'regular sections, denominators',sorted({r['denominator'] for r in arr}),'max radius',max(sum(map(abs,r['word'][:3])) for r in arr))
if __name__=='__main__':run()
