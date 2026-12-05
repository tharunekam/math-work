"""Certify independent rational points modulo the complete two-primary torsion."""
from fractions import Fraction
from itertools import combinations
from math import prod, isqrt
import json, subprocess
from finite_characters import add
from integral_classes import mask
from special_fiber_rank import gp

def independence(abc,points,primes):
    a,b,c=abc;roots=(-a*b,-a*c,-b*c);A=-sum(roots);B=sum(x*y for x,y in combinations(roots,2));C=-prod(roots)
    def sum_points(ps):
        out=None
        for p in ps:out=add(out,p,A,B)
        return out
    def on(p):return p is None or p[1]**2==prod(p[0]-z for z in roots)
    def word(p):
        if p is None:return 0
        x,y=p;z=[mask(x-e if x!=e else prod(e-f for f in roots if f!=e),primes) for e in roots[:2]];return z[0]+(z[1]<<len(primes))
    def relation(ps):
        piv={}
        for i,p in enumerate(ps):
            x=word(p);v=1<<i
            while x:
                j=x.bit_length()-1
                if j not in piv:piv[j]=(x,v);break
                k,m=piv[j];x^=k;v^=m
            if not x:return v
        return 0
    proc=subprocess.run([str(gp),'-fq'],input=f'E=ellinit([0,{A},0,{B},{C}]);print(elltors(E));\n',text=True,capture_output=True,check=True,timeout=60)
    assert not proc.stderr.strip();order,orders,gens=json.loads(proc.stdout)
    assert prod(orders)==order and len(orders)==len(gens)==2
    tor=[tuple(map(Fraction,g)) for g in gens];assert all(on(p) and sum_points([p]*n) is None and n%2==0 for p,n in zip(tor,orders));assert not relation(tor)
    ps=[tuple(map(Fraction,p)) for p in points];assert all(on(p) and p is not None for p in ps);steps=[]
    for _ in range(50):
        comb=relation(tor+ps)
        if not comb:break
        i=(comb.bit_length()-1)-2;assert i>=0
        p=sum_points(v for j,v in enumerate(tor+ps) if comb>>j&1);assert p is not None and word(p)==0
        x,y=p;rs=[]
        for e in roots:
            u=x-e;assert u>=0;v=Fraction(isqrt(u.numerator),isqrt(u.denominator));assert v*v==u;rs.append(v)
        if prod(rs)!=-y:rs[0]=-rs[0]
        assert prod(rs)==-y;s2=sum(u*v for u,v in combinations(rs,2));q=(x+s2,-y-sum(rs)*s2);assert on(q) and add(q,q,A,B)==p
        ps[i]=q;steps.append([comb,i,[str(v) for v in q]])
    assert not relation(tor+ps)
    return dict(torsion_orders=orders,torsion_points=gens,halvings=steps,independent_words=[word(p) for p in tor+ps],free_rank=len(ps))

if __name__=='__main__':
    from pathlib import Path
    from segments import rows
    from sympy import factorint
    base=Path(__file__).resolve().parent
    rs={tuple(r['abc']):r for p in base.glob('wide-ranks-*-of-8.jsonl') for r in rows(p)}
    for p in base.glob('wide-proof-main-*.jsonl'):
        for z in rows(p):
            if 'rank' not in z or z['kummer']==z['rank']:continue
            abc=z['abc'];a,b,c=abc;r=rs[tuple(abc)];roots=[a*b,a*c,b*c];disc=16*prod((x-y)**2 for x,y in combinations(roots,2));record=independence(abc,r['reduced'],[-1]+sorted(factorint(disc)));print(json.dumps([abc,record]),flush=True)
