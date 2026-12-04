"""Finite-field rank test for sections on the entire affine Sadowski conic."""
import sympy as S
from sympy.polys.rings import ring
from sympy import GF
from itertools import combinations,product
from functools import lru_cache
from pathlib import Path
import json,sys
import conic_lines as H
from conic_twist_fixed import modrows
vold=H.z;u=S.Symbol('u');kr=S.Rational(1,2)
def transform(p,d):return S.Poly(S.cancel(u**d*p.subs({H.k:kr,vold:7+1/u})),u).as_expr()
D0,Nv0,Nr0,Nc0=[transform(v,d) for v,d in [(H.D,2),(H.Nv,2),(H.Nr,2),(H.Nc,4)]]
groups=[];rational={}
for name,value in [('I',1),('O',0),('Z',-5),('P',4),('Q',3)]:
 factors=S.factor_list(Nv0-value*D0,u)[1]
 groups.append([])
 for i,(g,e) in enumerate(factors):
    assert e==1
    label=name+str(i);groups[-1].append(label);rational[label]=S.Poly(g,u).monic().as_expr()
def subsets(xs):return [list(t) for i in range(1+len(xs)) for t in combinations(xs,i)]
def classes():
 for a,b,c in product(subsets(groups[0]),subsets(groups[1]+groups[2]),subsets(groups[3]+groups[4])):
    out=[a+b,a+c,b+c]
    if all(sum(S.degree(rational[s],u) for s in t)%2==0 for t in out):yield out
class Prime:
 def __init__(self,p):
    self.p=p;self.R,self.z=ring('u',GF(p));R,z=self.R,self.z
    def cast(x):
        poly=S.Poly(x,u);return R.from_dict({(j,):int(t.p)*pow(int(t.q),-1,p)%p for j in range(poly.degree()+1) if (t:=poly.nth(j))})
    self.D,self.Nv,self.Nc=map(cast,(D0,Nv0,Nc0));self.facs={j:cast(t) for j,t in rational.items()}
    self.D=self.D # retain scaling in Nv-D and Nc-D²
    M=self.D.monic();self.M=M;assert M.degree()==2
    self.nonsquare=next(i for i in range(2,p) if pow(i,(p-1)//2,p)==p-1)
    if any(not M.evaluate(z,i) for i in range(p)):raise ValueError('split infinity prime')
    self.roots={}
    for i in range(p):
        for j in range(p):
            a=z*i+j;b=(a*a)%M;self.roots.setdefault(b,a)
 def inv(self,a,m):
    x,_,g=a.gcdex(m);assert g==self.R.one;return x%m
 def root(self,num,den,n):
    M=self.M
    a=((num%M)*self.inv(den%M,M))%M
    if a not in self.roots:return None
    f=self.roots[a];mod=M;pow2=1
    while pow2<n:
        pow2=min(2*pow2,n);mod=M**pow2
        top=(num*self.inv(den,mod))%mod
        f=((f+top*self.inv(f,mod))*pow(2,-1,self.p))%mod
    return f
 def rank(self,rows):
    p=self.p;piv={};inds=[]
    for i,row in enumerate(rows):
        x=row[:]
        for j,w in sorted(piv.items()):
            t=x[j]
            if t:x=[(a-t*b)%p for a,b in zip(x,w)]
        j=next((j for j,a in enumerate(x) if a),None)
        if j is None:continue
        inv=pow(x[j],-1,p);piv[j]=[a*inv%p for a in x];inds.append(i)
        if len(inds)==len(x):break
    return inds
 def analyze(self,d,L):
    R,z,p=self.R,self.z,self.p
    A,B,C=[S.prod([self.facs[s] for s in t],start=R.one) for t in L]
    degs=[v.degree() for v in (A,B,C)]
    l,j,h=[d+i-deg//2 for i,deg in enumerate(degs)]
    if min(l,j,h)<0:return []
    m=self.M**d;m2=m*m;rows=[]
    inv1=self.inv(self.Nv-self.D,m2);inv2=self.inv(self.Nc-self.D**2,m2)
    for s,t in product([1,self.nonsquare],repeat=2):
        S1=self.root(self.Nv*A,B*s,2*d);S2=self.root(self.Nc*A,C*t,2*d)
        row={'d':d,'labels':L,'s':s,'t':t,'ncols':l+1}
        if S1 is None or S2 is None:row['nonsquare_at_infinity']=True;rows.append(row);continue
        U=(s*B*S1*inv1)%m2;V=(t*C*S2*inv2)%m2
        columns=[]
        for i in range(l+1):
            F=z**i;g=(S1*F)%m;hh=(S2*F)%m
            R1=(S1*F-g)%m2;R2=(S2*F-hh)%m2
            W=(U*R1-V*R2)%m2;assert not W%m
            W=W.exquo(m)
            coeff=lambda P,n:int(P.get((n,),0))
            columns.append([coeff(g,n) for n in range(j+1,2*d)]+[coeff(hh,n) for n in range(h+1,2*d)]+[coeff(W,n) for n in range(2*d)])
        inds=self.rank([list(v) for v in zip(*columns)])
        row['rank']=len(inds);row['minor_rows']=inds;rows.append(row)
    return rows
def run(d,p):
 x=Prime(p);rows=[]
 for L in classes(): rows.extend(x.analyze(d,L))
 out=dict(degree=d,prime=p,Cdot=str(x.D),cases=len(rows),rows=rows)
 fn=Path(__file__).with_name(f'full-conic-{d}-p{p}.json');fn.write_text(json.dumps(out,separators=(',',':'))+'\n')
 print(d,p,len(rows),'nonsquare',sum('nonsquare_at_infinity' in r for r in rows),'surviving',[(r['labels'],r['s'],r['t'],r['rank'],r['ncols']) for r in rows if 'rank'in r and r['rank']<r['ncols']],flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
