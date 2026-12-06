"""Exact replay of relative-Frobenius subgroup obstruction, degrees 2--12."""
from math import gcd
from collections import Counter
import json

def rem(a,b):
    while a and a.bit_length()>=b.bit_length(): a^=b<<(a.bit_length()-b.bit_length())
    return a

def pgcd(a,b):
    while b: a,b=b,rem(a,b)
    return a

def mul(a,b,p):
    v=0
    while b:
        if b&1: v^=a
        b>>=1; a<<=1
    return rem(v,p)

def powf(a,d,p):
    v=1
    while d:
        if d&1: v=mul(v,a,p)
        a=mul(a,a,p); d>>=1
    return v

def poly_pow(a,d):
    v=1
    while d:
        if d&1:
            z=0; b=a
            while b:
                bit=b&-b; z^=v<<(bit.bit_length()-1); b^=bit
            v=z
        d>>=1
        if d:
            z=0; b=a
            while b:
                bit=b&-b; z|=1<<(2*(bit.bit_length()-1)); b^=bit
            a=z
    return v

def primitive(n):
    Q=1<<n; M=Q-1
    for p in range(Q+1,2*Q,2):
        logs=[-1]*Q; exp=[]; a=1
        for i in range(M):
            if logs[a]>=0: break
            logs[a]=i; exp.append(a); a<<=1
            if a&Q: a^=p
        if len(exp)==M and a==1:
            assert all(l>=0 for l in logs[1:])
            return p,logs,exp
    raise RuntimeError(n)

stats=Counter()
unique=set(); budget=set(); proper=set(); only_relative=set(); examples=[]
for n in range(2,13):
    Q=1<<n; M=Q-1; p,logs,exp=primitive(n)
    def power(x,d): return exp[(logs[x]*d)%M] if x else (0 if d else 1)
    def ratio(x,y): return exp[(logs[x]-logs[y])%M]
    ks=[k for k in range(1,n) if n%k==0]
    cache={}
    for d in range(1,M):
        if gcd(d,M)!=1: continue
        stats['unit_exponents']+=1
        A=gcd(d-1,M); B=gcd(d+1,M); key=A,B
        if key not in cache:
            tests=[]
            for k in ks:
                q=1<<k; L=gcd(M,A*(q-1))
                assert L==gcd(M,(d-1)*(q-1))
                for kind,C in [('fixed',A),('swap',B)]:
                    hits=[]; bad=[]
                    for i in range(1,C):
                        t=exp[i*(M//C)]
                        r=t^1 if kind=='fixed' else t^power(t,M-1)
                        assert r!=0
                        if logs[r]%(M//L): continue
                        hits.append(t)
                        e=power(t,q*q)
                        if e!=t and e!=power(t,M-1): bad.append(t)
                    if n<=8:
                        P=poly_pow(3,L)^1 if kind=='fixed' else poly_pow(5,L)^(1<<L)
                        g=pgcd((1<<C)^1,P)
                        assert g.bit_length()-1==len(hits)
                        if (n//k)%2:
                            Korder=gcd(C,q-1)
                            expected={exp[i*(M//Korder)] for i in range(1,Korder)}
                            assert expected<=set(hits)
                            assert len(hits)==len(expected)+len(bad)
                        stats['polynomial_gcd_checks']+=1
                    tests.append((k,kind,tuple(hits),tuple(bad)))
            cache[key]=tests
        tests=cache[key]
        has_k1=any(k==1 and bad for k,kind,hits,bad in tests)
        for k,kind,hits,bad in tests:
            stats['relative_subfield_tests']+=1
            stats['qualifying_roots']+=len(hits)
            if not bad: continue
            stats['violated_tests']+=1; stats['bad_roots']+=len(bad)
            if k>1: proper.add((n,d))
            t=bad[0]; q=1<<k
            r=t^1 if kind=='fixed' else t^power(t,M-1)
            x=ratio(t,r); out=power(r,1-d)
            assert power(out,q)==out
            pts=set(); z=x
            for _ in range(n//k):
                pts.add(z); pts.add(z^1); z=power(z,q)
                if len(pts)>=6: break
            assert len(pts)==6 and all(powf(v,d,p)^powf(v^1,d,p)==out for v in pts)
            stats['certificates']+=1; stats['original_derivative_inputs']+=6
            unique.add((n,d))
            if A*(A+B)<=4*M: budget.add((n,d))
            if k>1 and not has_k1:
                only_relative.add((n,d))
                if len(examples)<20:
                    examples.append(dict(n=n,d=d,A=A,B=B,k=k,kind=kind,t=t,output=out,points=sorted(pts),modulus=p))
    print(n,'done',flush=True)
res=dict(stats)
res.update(excluded_exponents=len(unique),with_budget=len(budget),with_k_gt_1=len(proper),with_k_gt_1_not_k1=len(only_relative))
assert res==dict(unit_exponents=5032,polynomial_gcd_checks=226,relative_subfield_tests=27824,qualifying_roots=157290,violated_tests=1663,bad_roots=63286,certificates=1663,original_derivative_inputs=9978,excluded_exponents=613,with_budget=544,with_k_gt_1=521,with_k_gt_1_not_k1=19)
print(json.dumps(res,indent=2))
json.dump(dict(res,examples=examples),open('evidence.json','w'),indent=2)
