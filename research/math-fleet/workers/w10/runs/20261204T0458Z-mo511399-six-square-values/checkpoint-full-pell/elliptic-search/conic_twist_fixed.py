"""Complete fixed-k polynomial section check when the split discriminant is irreducible."""
import sympy as S
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
import json,sys
from pade_sections import labels
from cubic_sections import qall
v=S.Symbol('v');p=1000003
def f(x):return S.factor(x)
def rev(poly):
    h=S.Poly(poly,v).monic();return [Q(a) for a in h.all_coeffs()]
def params(k):
    Z=-(k+2)/k;m=k*k*(1-k)/(1+k);c=1+m*v*(v-Z)
    A=(k*k-2*k-1)*v+k*k-1;B=k*k*v*v+(k*k-1)*v-2*k-2
    delta=f(A*A-4*B)
    return Z,c,delta,{'I':v-1,'O':v,'Z':v-Z,'P':v-1/k**2,'Q':v-(1+k)/(1-k),'T':delta}
def exact_square(e):
    num,den=S.fraction(f(e));ac,aa=S.factor_list(num);bc,bb=S.factor_list(den)
    return all(n%2==0 for _,n in aa+bb) and S.sqrt(ac/bc).is_Rational
def matrix_data(d,facs,c,Z,mod):
    def cv(x):return (x.numerator*pow(x.denominator,-1,p))%p if mod else x
    def red(x):return x%p if mod else x
    inv2=pow(2,-1,p) if mod else Q(1,2)
    def coeff(x,n):return x[n] if 0<=n<len(x) else 0
    def prod(x,y,N):
        return [red(sum(x[i]*coeff(y,n-i) for i in range(min(n+1,len(x))))) for n in range(min(N+1,len(x)+len(y)-1))]
    def series(P,B,N):
        s=[1];ss=[1]
        for n in range(1,N+1):
            h=red(coeff(P,n)-sum(B[i]*ss[n-i] for i in range(1,min(n+1,len(B)))))
            s.append(red((h-sum(s[i]*s[n-i] for i in range(1,n)))*inv2));ss.append(h)
        return s
    def divlin(x,b,N):
        a=[];l=0
        for j in range(N+1):l=red(coeff(x,j)+b*l);a.append(l)
        return a
    N=2*d-1; A,B,C,chat=[[cv(a) for a in rev(poly)] for poly in (*facs,c)]
    l=(d-(len(A)-1))//2;j=(d+1-(len(B)-1))//2;h=(d+2-(len(C)-1))//2
    if min(l,j,h)<0:return None
    S1=series(A,B,N);S2=series(prod(chat,A,N),C,N)
    U=divlin(prod(B,S1,N),1,N);V=divlin(prod(C,S2,N),cv(Q(Z)),N)
    rows=[[coeff(S1,n-i) for i in range(l+1)] for n in range(j+1,d)]
    rows+=[[coeff(S2,n-i) for i in range(l+1)] for n in range(h+1,d)]
    for n in range(d,2*d):
        rows.append([red(sum(U[n-e]*coeff(S1,e-i) for e in range(j+1,n+1))-sum(V[n-e]*coeff(S2,e-i) for e in range(h+1,n+1))) for i in range(l+1)])
    return l,S1,rows
def modrows(rows):
    piv={};inds=[]
    for i,rr in enumerate(rows):
        v=rr[:]
        for j,w in sorted(piv.items()):
            c=v[j]
            if c:v=[(x-c*y)%p for x,y in zip(v,w)]
        j=next((i for i,a in enumerate(v) if a),None)
        if j is None:continue
        a=pow(v[j],-1,p);piv[j]=[a*x%p for x in v];inds.append(i)
        if len(piv)==len(v):break
    return inds
def run(k):
    Z,c,delta,ps=params(k);disc=f(S.discriminant(delta,v))
    assert not S.sqrt(disc).is_Rational
    rows=[]
    for d in range(1,32,2):
        for base in labels():
          for j in range(3):
            L=[list(t) for t in base];L[j].append('T')
            ff=[S.Poly(S.prod(ps[s] for s in t),v).monic().as_expr() for t in L]
            if any(S.degree(ff[i],v)>d+i for i in range(3)):continue
            tag=list(map(''.join,L));row=dict(d=d,label=tag)
            if d==1:
                A,B,_=ff;z=-A.subs(v,0);r=S.Symbol('r')
                if S.degree(B,v)==2:
                    rr=[] if not B.subs(v,0) else [1/B.subs(v,0)]
                else:rr=list(S.ground_roots((r*z+1)**2-4*r,r))
                row['solutions']=[]
                for r0 in rr:
                    if not r0:continue
                    x=f(r0*(v-z)-1)
                    if exact_square((1+x)*(1+v*x)*(1+c*x)/delta):row['solutions'].append(str(x))
                rows.append(row);continue
            l,S1,mtx=matrix_data(d,ff,c,Z,True)
            inds=modrows(mtx)
            if len(inds)==l+1:row['mod_minor_rows']=inds;rows.append(row);continue
            l,S1,mtx=matrix_data(d,ff,c,Z,False)
            ns=S.Matrix(mtx).nullspace();row['rational_nullity']=len(ns);row['solutions']=[]
            if len(ns)>1:row['unresolved']=True
            elif ns and ns[0][0]:
                F=ns[0]/ns[0][0];rd=sum(F[i]*S1[d-i] for i in range(l+1))
                if rd:
                    a=1/(2*rd);y=sum(F[i]*v**(l-i) for i in range(l+1))
                    x=f(-1+a*ff[0]*y*y)
                    if exact_square((1+x)*(1+v*x)*(1+c*x)/delta):row['solutions'].append(str(x))
            rows.append(row)
    return dict(k=str(k),discriminant=str(delta),prime=p,rows=rows,solutions=sorted({s for r in rows for s in r.get('solutions',[])}))
if __name__=='__main__':
 k=S.Rational(sys.argv[1]);out=run(k)
 print('k',k,'labelcases',len(out['rows']),'unresolved',sum(r.get('unresolved',False) for r in out['rows']),'solutions',out['solutions'])
 Path(__file__).with_name(f'twist-{k.p}_{k.q}.json').write_text(json.dumps(out,indent=2)+'\n')
