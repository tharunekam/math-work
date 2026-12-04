"""The first three symbolic moments, with all long labels eliminated."""
from fractions import Fraction
from math import gcd,lcm
from ortools.sat.python import cp_model

def enforce(model,terms,constant):
    M=lcm(constant.denominator,*(w.denominator for x,w in terms))
    weights=[int(w*M)for x,w in terms];xs=[x for x,w in terms];rhs=-int(M*constant);bound=sum(map(abs,weights))+abs(rhs)
    if bound<1<<58:model.add(cp_model.LinearExpr.weighted_sum(xs,weights)==rhs)
    rem=M;mods=[];p=2
    while rem>1:
        pp=1
        while rem%p==0:pp*=p;rem//=p
        if pp>1:mods.append(pp)
        p+=1
    r=bound//M+1
    while gcd(r,M)!=1:r+=1
    if r>1:mods.append(r)
    for m in mods:
        reduced=[(w+m//2)%m-m//2 for w in weights];used=[(x,w)for x,w in zip(xs,reduced)if w]
        target=rhs%m
        if not used:
            if target:model.add(False)
            continue
        lo=sum(min(w,0)for x,w in used)-target;hi=sum(max(w,0)for x,w in used)-target
        low=-((-lo)//m);high=hi//m
        if low>high:model.add(False);continue
        v=model.new_int_var(low,high,'')
        model.add(cp_model.LinearExpr.weighted_sum([x for x,w in used],[w for x,w in used])==m*v+target)

def add_moments(m,raw,fixed,vars,ends):
    def signature(a,b):
        d=b-a;t=a+b
        return (Fraction(1,d),Fraction(t,d),Fraction(t*t,d)+16*d)
    D0=sum(1-2*k for u,k in raw);D1=sum((1-2*k)*u for u,k in raw)
    constants=[Fraction(),Fraction(4*D0),Fraction(16*D1)];terms=[[],[],[]]
    for a,b in fixed:
        if min(a,b)>=0:
            for j,v in enumerate(signature(a,b)):constants[j]+=v
    for (a,b),x in vars.items():
        if min(a,b)>=0:
            for j,v in enumerate(signature(a,b)):terms[j].append((x,v))
    for k,xs in ends.items():
        for u,x in xs:
            terms[1].append((x,Fraction(4*(2*k-1))));terms[2].append((x,Fraction(16*u*(2*k-1))))
    for vs,c in zip(terms,constants):enforce(m,vs,c)
