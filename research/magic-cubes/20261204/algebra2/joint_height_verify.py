"""Independent verification of the finite, real and parameter bounds at k=5,6,7."""
from fractions import Fraction as F
from math import comb,gcd,isqrt
from functools import cache
from pathlib import Path
import ast,subprocess,sys
from collections import Counter
from index_four_verify import plus
root=Path(__file__).resolve().parent.parent

def gp_forms():
    src=(root/'global/full_multiple_intersections.gp').read_text().split('checkroot(')[0]
    src+=r'''
L=lower_maps(x,10);
emit(k,n,f)={my(a=numerator(f),b=denominator(f),c=content(concat(Vec(a),Vec(b))),s=polresultant(a,b),t=gcd(pollead(a)*if(poldegree(a)>=poldegree(b),1,0),pollead(b)*if(poldegree(b)>=poldegree(a),1,0)));if(s==0||abs(s)!=3^valuation(s,3)||abs(t)!=3^valuation(t,3),error("unexpected resultant prime"));print(k," ",n," ",Vecrev(a/c)," ",Vecrev(b/c))};
for(k=5,7,emit(k,0,-getv(L,-k)/getv(L,k));for(n=-10,10,if(n && abs(n)!=k && n^2<=2*k^2+4,emit(k,n,getv(L,n)/getv(L,k)))));
foreach([-6,-4,9,-3],h,emit(h,0,-getv(L,-h)/getv(L,h));emit(h,1,1/getv(L,h)));
'''
    proc=subprocess.run([str(root/'elliptic/runtime/usr/bin/gp'),'-fq','-s','256M'],input=src,text=True,capture_output=True,check=True)
    assert '***' not in proc.stderr,proc.stderr
    out={}
    for line in proc.stdout.splitlines():
        k,n,pairs=line.split(' ',2)
        v,w=pairs.split('] [');v+=']';w='['+w
        a,b=[tuple(ast.literal_eval(s)) for s in (v,w)]
        d=max(len(a),len(b));out[int(k),int(n)]=(a+(0,)*(d-len(a)),b+(0,)*(d-len(b)))
    return out

def v3(x):
    if not x:return 10**8
    x=abs(x);j=0
    while x%3==0:x//=3;j+=1
    return j

def shift(coeffs,c):
    # Taylor coefficients from Horner; no derivatives or floating point.
    v=[]
    for a in reversed(coeffs):
        v=[a+(v[0]*c if v else 0)]+[v[j-1]+v[j]*c for j in range(1,len(v))]+([v[-1]] if v else [])
    return v

def disk_gcd(pair,j,m):
    polys=[shift(f,j) for f in pair]
    e=min(v3(v[0]) for v in polys)
    step=v3(m)
    weights=[min((v3(t)+i*step for i,t in enumerate(v[1:],1)),default=10**8) for v in polys]
    return e if min(weights)>=e and any(v3(v[0])==e and w>e for v,w in zip(polys,weights)) else None

def vp_joint(V,R):
    def go(j,m):
        a=disk_gcd(V,j,m);b=disk_gcd(R,j,m)
        if a is not None and b is not None:return a-b
        assert m<3**6
        return max(go(j+i*m,3*m) for i in range(3))
    finite=max(go(j,3) for j in range(3))
    V,R=[tuple(poly[::-1] for poly in pair) for pair in (V,R)]
    return max(finite,go(0,3))

def real_ratio(V,R,threshold):
    # Simultaneous Taylor numerators for z=(c+t)/s, |t|≤1.
    def converge(c,s):
        def norm(f):
            d=len(f)-1
            # Polynomial of t before division by s^d.
            row=shift([z*s**(d-i) for i,z in enumerate(f)],c)
            return abs(row[0]),sum(map(abs,row[1:]))
        lower=max(a-b for a,b in map(norm,V))
        upper=max(a+b for a,b in map(norm,R))
        delta=len(V[0])-len(R[0])
        if lower>0 and upper*s**delta*threshold.denominator<lower*threshold.numerator:return 1
        assert s<2**13
        return converge(2*c-1,2*s)+converge(2*c+1,2*s)
    count=converge(0,1)
    V,R=[tuple(poly[::-1] for poly in pair) for pair in (V,R)]
    return count+converge(0,1)

def census(k,cap):
    count=Counter()
    for b in range(1,cap+1):
        for a in range(-cap,cap+1):
            if a in (0,b,-b) or gcd(a,b)!=1:continue
            G=(F(1),F(a,b));P={1:G}
            for n in range(2,isqrt(2*k*k+4)+1):
                i=n//2;P[n]=plus(P[i],P[n-i],lambda x:x)
            for n in list(P):
                x,y=P[n];P[-n]=(-y,-x)
            lo,hi=P[k]
            if not lo or hi/lo<=1:continue
            r=hi/lo
            hits=0
            for n,(x,y) in P.items():
                if abs(n)==k:continue
                v=x/lo
                if v>1 and v.numerator<=r.numerator:
                    assert (y/lo)**3==v**3+r**3-1
                    hits+=1
            count[hits]+=1
    return count

if __name__=='__main__':
    allmaps=gp_forms()
    for k,H in [(5,2),(6,1),(7,3)]:
        R=allmaps[k,0]
        for n in sorted(n for a,n in allmaps if a==k and n and k%abs(n)):
            V=allmaps[k,n];gap=len(V[0])-len(R[0])
            specific={(5,2):2,(5,-2):2,(7,2):2,(7,-2):3}.get((k,n),1)
            e=vp_joint(V,R);thresh=F((specific+1)**gap,3**e)
            cells=real_ratio(V,R,thresh)
            print('k n',k,n,'degree gap',gap,'exact joint v3 max',e,'real Taylor cells',cells,'cap',specific,flush=True)
        c=census(k,H);print('index',k,'admissible signed-neighbor counts at all positive pivots',dict(c),flush=True)
        assert c==({0:2} if k==5 else {0:4} if k==7 else {})
    for k in (6,-6,-4,9,-3):
        V,R=allmaps[k,1],allmaps[k,0]
        assert all(a==b for a,b in zip(V[1],R[1])) or all(a==-b for a,b in zip(V[1],R[1]))
        assert vp_joint(V,R)==vp_joint(R,V)==0
        print('signed divisor case',k,'denominator same up to sign; all primitive specializations have identical gcd.',flush=True)
