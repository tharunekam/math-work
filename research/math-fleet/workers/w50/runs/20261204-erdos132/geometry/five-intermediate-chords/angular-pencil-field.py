"""Univariate arithmetic over Q[u]/f for exact signed observer pencils.

Coefficient lists in the observer variable are ascending. The zero
polynomial is the empty list. Every gcd and squarefree support is monic.
"""
from flint import fmpq_poly
K=fmpq_poly
class Pencil:
    def __init__(self,phase):
        self.f=K(phase);self.zero=K([]);self.one=K([1])
    def coeff(self,p):return K(p)%self.f
    def inverse(self,p):
        g,s,_=p.xgcd(self.f)
        if g.degree()!=0:raise ZeroDivisionError('nonunit in irreducible angular field')
        return s/g[0]
    def trim(self,a):
        while a and not a[-1]:a.pop()
        return a
    def const(self,x):return [x] if x else []
    def add(self,a,b):
        return self.trim([(a[i] if i<len(a) else self.zero)+(b[i] if i<len(b) else self.zero) for i in range(max(len(a),len(b)))])
    def sub(self,a,b):
        return self.trim([(a[i] if i<len(a) else self.zero)-(b[i] if i<len(b) else self.zero) for i in range(max(len(a),len(b)))])
    def scalar(self,a,c):return self.trim([v*c%self.f for v in a])
    def mul(self,a,b):
        if not a or not b:return []
        c=[self.zero]*(len(a)+len(b)-1)
        for j,u in enumerate(a):
            for k,v in enumerate(b):c[j+k]=c[j+k]+u*v
        return self.trim([v%self.f for v in c])
    def monic(self,a):
        if not a:return []
        return self.scalar(a,self.inverse(a[-1]))
    def qr(self,a,b):
        if not b:raise ZeroDivisionError('zero polynomial divisor')
        r=a[:];q=[self.zero]*max(0,len(a)-len(b)+1)
        if len(r)<len(b):return [],r
        inv=self.inverse(b[-1])
        while len(r)>=len(b):
            i=len(r)-len(b);v=r[-1]*inv%self.f;q[i]=v
            for j,w in enumerate(b):r[i+j]=r[i+j]-(v*w%self.f)
            self.trim(r)
        return self.trim(q),r
    def quot(self,a,b):
        q,r=self.qr(a,b);assert not r
        return q
    def gcd(self,a,b):
        while b:
            if len(b)==1:return [self.one]
            a,b=b,self.qr(a,b)[1]
        return self.monic(a)
    def sf(self,a):
        if len(a)<2:return [self.one] if a else []
        der=self.trim([v*i for i,v in enumerate(a) if i])
        return self.monic(self.quot(a,self.gcd(a,der)))
    def union(self,polys):
        out=[self.one]
        for p in polys:
            if not p:return []
            q=self.sf(p);out=self.mul(out,self.quot(q,self.gcd(out,q)))
        return out
    def restrict(self,cap,options):
        if any(not a for a in options):return cap
        if not cap:return self.union(options)
        excluded=cap
        for p in options:
            excluded=self.quot(excluded,self.gcd(excluded,p))
            if len(excluded)==1:break
        return self.quot(cap,excluded)
    def atoms(self,masks):
        atoms=[]
        for p,word in masks:
            left=p;new=[]
            for atom,ids in atoms:
                if len(left)==1:
                    new.append((atom,ids));continue
                g=self.gcd(left,atom)
                if len(g)==1:new.append((atom,ids));continue
                rest=self.quot(atom,g)
                if len(rest)>1:new.append((rest,ids))
                new.append((g,ids|{word}));left=self.quot(left,g)
            if len(left)>1:new.append((left,{word}))
            atoms=new
        return atoms
