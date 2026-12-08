"""Exact incidence in a fixed trace-pair field. The fifth phase is the remaining variable."""
from functools import lru_cache
from pathlib import Path
import json,subprocess
from flint import fmpq_poly

class FieldPolynomials:
    def __init__(self,modulus):
        self.modulus=modulus;self.zero=fmpq_poly([]);self.one=fmpq_poly([1])
    def clean(self,a):
        a=[t%self.modulus for t in a]
        while a and not a[-1]:a.pop()
        return a
    def inv(self,a):
        g,r,_=a.xgcd(self.modulus);assert g==1;return r%self.modulus
    def scale(self,a,k):return self.clean([v*k for v in a])
    def add(self,a,b):return self.clean([(a[i] if i<len(a) else self.zero)+(b[i] if i<len(b) else self.zero) for i in range(max(len(a),len(b)))])
    def mul(self,a,b):
        c=[self.zero]*(len(a)+len(b))
        for i,v in enumerate(a):
            for j,w in enumerate(b):c[i+j]+=v*w
        return self.clean(c)
    def monic(self,a):return self.scale(a,self.inv(a[-1])) if a else []
    def divrem(self,a,b):
        assert b
        rem=a.copy();quo=[];inv=self.inv(b[-1])
        while len(rem)>=len(b):
            k=len(rem)-len(b);c=(rem[-1]*inv)%self.modulus
            quo=self.add(quo,[self.zero]*k+[c]);rem=self.add(rem,[self.zero]*k+self.scale(b,-c))
        return quo,rem
    def gcd(self,a,b):
        while b:a,b=b,self.divrem(a,b)[1]
        return self.monic(a)
    def quotient(self,a,b):
        q,r=self.divrem(a,b);assert not r;return q
    def sqfree(self,a):
        a=self.monic(a)
        if len(a)<2:return a
        d=self.clean([i*c for i,c in enumerate(a) if i]);return self.quotient(a,self.gcd(a,d))
    def lcm(self,a,b):return self.monic(self.mul(a,self.quotient(b,self.gcd(a,b))))
    def specialize(self,raw,p,q):
        if not raw:return []
        u,v,w=(min(t[i] for t in raw) for i in range(3))
        pp=[self.one];qq=[self.one]
        for _ in range(max(t[0] for t in raw)-u):pp.append(pp[-1]*p%self.modulus)
        for _ in range(max(t[1] for t in raw)-v):qq.append(qq[-1]*q%self.modulus)
        z=[self.zero]*(1+max(t[2] for t in raw)-w)
        for a,b,c,d in raw:z[c-w]+=int(d)*pp[a-u]*qq[b-v]
        return self.clean(z)

@lru_cache(None)
def source(w):
    return json.loads(subprocess.check_output(['node',str(Path(__file__).with_name('mixed-spoke-phase-systems.js')),'full',','.join(map(str,w))]))

def allowed(A,p,q,w):
    r=source(tuple(w));ev=lambda t:A.specialize(t,p,q)
    f=A.gcd(ev(r['line']),ev(r['norm']))
    if len(f)==1:return [A.one]
    guards=[ev(g) for g in r['guards']]
    if not all(guards):return [A.one]
    union=[A.one]
    for o in r['options']:
        h=A.gcd(f,ev(o))
        if not h:return None
        if len(h)<2:continue
        h=A.sqfree(h)
        for g in guards:
            h=A.quotient(h,A.gcd(h,g))
            if len(h)<2:break
        if len(h)>1:union=A.lcm(union,h)
    return union

def concurrent(A,p,q,words,ids,minimum=8):
    parts=[];unrestricted=[]
    for k in ids:
        h=allowed(A,p,q,words[k])
        if h is None:unrestricted.append(k);continue
        if len(h)<2:continue
        old=parts;parts=[]
        for d,rec in old:
            e=A.gcd(h,d)
            if len(e)<2:parts.append((d,rec));continue
            qd=A.quotient(d,e);h=A.quotient(h,e)
            parts.append((e,rec+[k]))
            if len(qd)>1:parts.append((qd,rec))
        if len(h)>1:parts.append((h,[k]))
    return unrestricted,[(r,sorted(unrestricted+v)) for r,v in parts if len(unrestricted)+len(v)>=minimum]
