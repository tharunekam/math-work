"""Independently enumerate every higher-degree finite elliptic group in polynomial coordinates."""
import ast
import json
from functools import lru_cache
from pathlib import Path
base=Path(__file__).resolve().parent
class Field:
    def __init__(self,p,cp):
        self.p=p
        self.poly=list(reversed(cp));self.f=len(cp)-1;self.q=p**self.f
        assert self.poly[-1]==1
        self.vec=[[(x//p**j)%p for j in range(self.f)] for x in range(self.q)]
        q=self.q;self.logs=[-1]*q;self.exps=[]
        for v in range(2,q):
            x=1;log=[-1]*q;exp=[]
            while log[x]<0:
                log[x]=len(exp);exp.append(x);x=self.raw(x,v)
            if len(exp)==q-1:
                self.exps=exp*2;self.logs=log;break
        assert self.exps
    def enc(self,cs):return sum((c%self.p)*self.p**j for j,c in enumerate(cs))
    def raw(self,a,b):
        cs=[0]*(2*self.f-1)
        for i,x in enumerate(self.vec[a]):
            for j,y in enumerate(self.vec[b]):cs[i+j]+=x*y
        for j in range(len(cs)-1,self.f-1,-1):
            for i,x in enumerate(self.poly[:-1]):cs[j-self.f+i]-=cs[j]*x
        return self.enc(cs[:self.f])
    def add(self,a,b):return self.enc([x+y for x,y in zip(self.vec[a],self.vec[b])])
    def sub(self,a,b):return self.enc([x-y for x,y in zip(self.vec[a],self.vec[b])])
    def mul(self,a,b):return self.exps[self.logs[a]+self.logs[b]] if a and b else 0
    def div(self,a,b):
        assert b
        return self.exps[(self.logs[a]-self.logs[b])%(self.q-1)] if a else 0
    def sqrts(self,a):
        if a==0:return (0,)
        l=self.logs[a]
        if l%2:return ()
        h=self.exps[l//2];return h,self.sub(0,h)
    def eval(self,cs,x):
        z=0
        for c in reversed(cs):z=self.add(self.mul(z,x),c)
        return z
@lru_cache(None)
def ff(p,c):return Field(p,c)
def rec(row):
    p,ii,wi,f,cp,g,q,ec,lam,mask,dirs=row;F=ff(p,tuple(cp));A=F.add;S=F.sub;M=F.mul;D=F.div
    a2,a4,a6=ec;z0=(-18 if ii==1 else 18)%p
    aa,b,c,d=g[4],g[3],g[2],g[1]
    tmap={}
    for t in dirs:
        pts=[]
        if t==p:
            for w in F.sqrts(aa):pts.append((M(2,M(q,w)),A(M(q,b),M(d,w))))
        else:
            z=(9*t-z0)%p
            for w in F.sqrts(F.eval(g,z)):
                if z==0:
                    if w==q:P=None
                    else:
                        x=S(D(M(d,d),M(4,M(q,q))),c)
                        P=x,D(S(0,A(M(d,x),M(2,M(M(q,q),b)))),M(2,q))
                else:
                    x=D(A(M(2,M(q,A(w,q))),M(d,z)),M(z,z))
                    y=D(S(S(M(S(M(x,x),M(4,M(M(q,q),aa))),z),M(d,x)),M(2,M(M(q,q),b))),M(2,q))
                    P=x,y
                pts.append(P)
        for P in pts:
            if P is not None:
                x,y=P;assert M(y,y)==F.eval((a6,a4,a2,1),x)
            assert P not in tmap or tmap[P]==t
            tmap[P]=t
    ans=[set(),set()]
    if None in tmap:ans[0].add(tmap[None])
    for x in range(F.q):
        for y in F.sqrts(F.eval((a6,a4,a2,1),x)):
            deriv=A(A(M(3,M(x,x)),M(2,M(a2,x))),a4)
            char=F.logs[S(x,lam) if x!=lam else deriv]%2
            if y:
                slope=D(deriv,M(2,y));x2=S(S(M(slope,slope),a2),M(2,x))
                P=(x2,S(M(slope,S(x,x2)),y))
            else:P=None
            if P in tmap:ans[char].add(tmap[P])
    return [p,ii,wi,f,mask,sorted(ans[0]),sorted(ans[1])]
orig={tuple(k[:4]):k for line in (base.parent/'matching-descent'/'high.txt').read_text().splitlines() if line.startswith('HIGH ') for k in [ast.literal_eval(line[5:])]}
n=0
for line in (base/'field_tables.txt').read_text().splitlines():
    if line.startswith('FIELD '):
        row=ast.literal_eval(line[6:]);z=rec(row);assert orig[tuple(z[:4])]==z,(z[:4],z[-2:],orig[tuple(z[:4])][-2:]);n+=1
assert n==len(orig)
print(json.dumps(dict(higher_residue_tables_checked=n,all_equal=True)))
