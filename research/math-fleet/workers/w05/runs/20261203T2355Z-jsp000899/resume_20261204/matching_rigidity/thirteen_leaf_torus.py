"""Exact one-parameter closure in a cyclotomic coefficient field."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd,lcm
from sympy import Poly,QQ,symbols
from thirteen_leaf_binary import shapes,forms
from thirteen_leaf_ternary import classes
t=symbols('t')

def solve(w,core,b,counts,rel):
    target=rel.index(-1)
    a,c=[i for i in range(3) if i!=target]
    angles=[None]*3;angles[a]=(1,0);angles[c]=(0,1)
    angles[target]=(rel[a],rel[c])
    A=sum(m*v[0] for m,v in zip(counts,angles))
    B=sum(m*v[1] for m,v in zip(counts,angles))
    g=gcd(A,B);p=A//g;q=B//g
    i=pow(q,-1,p) if p>1 else 0
    j=(i*q-1)//p
    assert i*q-j*p==1
    if g==1:field=QQ;zeta=QQ(-1)
    else:field=QQ.cyclotomic_field(2*g);zeta=field.unit
    one=Poly(1,t,domain=field);T=Poly(t,t,domain=field);zero=one-one
    def data(sign):
        v=[zeta**((sign*(-j*u+i*v))%(2*g)) for u,v in angles]
        powers=[sign*(q*u-p*v) for u,v in angles]
        return forms(w,core,b,v,powers)
    k,loc=data(1); ki,loci=data(-1)
    def cleared(seq):
        cs={}
        for s,n in seq:cs[n]=cs.get(n,field.zero)+s
        cs={n:v for n,v in cs.items() if v}
        if not cs:return zero
        low=min(cs)
        return Poly.from_dict({(n-low,):v for n,v in cs.items()},(t,),domain=field)
    F=cleared(k).gcd(cleared(ki))
    assert not F.is_zero
    F=F.sqf_part()
    if F.degree()<=0:return 'closure'
    ex=[q*u-p*v for u,v in angles]
    phases=[zeta**((-j*u+i*v)%(2*g)) for u,v in angles]
    for a in range(3):
        for e,s in [(0,1),(0,-1)]+[(ex[c],phases[c]) for c in range(a)]:
            f=cleared([(phases[a],ex[a]),(-s,e)])
            F=F.exquo(F.gcd(f))
    for order in range(1,27):
        if lcm(order,2*g)<=26:F=F.exquo(F.gcd(T**order-one))
    if F.degree()<=0:return 'excluded angle'
    def check(f):
        @lru_cache(None)
        def power(k):
            base=T if k>=0 else T.invert(f)
            return (base**abs(k)).rem(f)
        def ev(seq):
            return sum((power(n).mul_ground(s) for s,n in seq),zero).rem(f)
        fw=list(map(ev,loc)); bw=list(map(ev,loci))
        if len(set(fw))<13:return 'coincident'
        vals=[]
        for i,j in combinations(range(13),2):
            v=((fw[i]-fw[j])*(bw[i]-bw[j])).rem(f)
            if v not in vals:vals.append(v)
            if len(vals)==9:break
        if len(vals)<9:return 'unresolved'
        for a,b in combinations(vals,2):
            d=(a-b).gcd(f)
            if d.degree()>0:
                assert d.degree()<f.degree()
                s={check(d),check(f.exquo(d))}
                return 'unresolved' if 'unresolved' in s else 'split'
        return 'nine'
    return check(F)

def run():
    counts=Counter()
    for w,core,short,cov in shapes():
        if cov==13:continue
        results=Counter()
        for b,n,rels in classes(w,core,short):
            if len(rels)!=1:results['relations '+str(len(rels))]+=1;continue
            ans=solve(w,core,b,n,rels[0])
            results[ans]+=1
            if ans=='unresolved':print('residual',w,b,n,rels,flush=True)
        print('shape',w,dict(results),flush=True)
        counts.update(results)
    print('total',dict(counts),flush=True)
    assert counts['unresolved']==0 and counts['relations 0']==48
if __name__=='__main__':run()
