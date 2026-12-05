"""Dujella–Kazalicki–Petričević source formulas and a height-controlled marked-pool search."""
from fractions import Fraction as Q
from math import isqrt,prod,lcm,gcd
from itertools import combinations,product
from pathlib import Path
from collections import Counter
import json,sys
base=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(base/'campbell'))
from shape import normalize

def root(z):
    z=Q(z);p,q=z.as_integer_ratio()
    if p<0:return None
    y,b=isqrt(p),isqrt(q)
    return Q(y,b) if y*y==p and b*b==q else None
def ec(abc):
    A,B,C=abc;return sorted([-a*b for a,b in combinations(abc,2)])
def value(rs,x):return prod(x-r for r in rs)
def add(rs,P,R):
    if P is None:return R
    if R is None:return P
    x,y=P;z,w=R
    if x==z and y==-w:return None
    m=(w-y)/(z-x) if x!=z else sum((x-r)*(x-s) for r,s in combinations(rs,2))/(2*y)
    xx=m*m+sum(rs)-x-z; yy=m*(x-xx)-y;assert yy*yy==value(rs,xx)
    return xx,yy
def neg(P):return None if P is None else (P[0],-P[1])
def mul(rs,P,n):
    if n<0:return mul(rs,neg(P),-n)
    out=None
    while n:
        if n%2:out=add(rs,out,P)
        P=add(rs,P,P);n//=2
    return out
def halves(rs,P):
    if P is None:return []
    x,y=P;v=[root(x-r) for r in rs]
    if any(z is None for z in v):return []
    out={}
    for signs in product([1,-1],repeat=3):
        a,b,c=[i*e for i,e in zip(v,signs)]
        if a*b*c!=-y:continue
        h=a*b+b*c+c*a;H=x+h,-y-(a+b+c)*h
        assert value(rs,H[0])==H[1]**2 and add(rs,H,H)==P
        out[H[0]]=H
    return list(out.values())
def triple(u,v):
    return 2*u/(u*u-1),2*v/(v*v-1),2*(u*u-1)*(v*v-1)/(u*v-u-v-1)**2
def sext(abc,n):
    rs=ec(abc);p=prod(abc);P=(Q(0),p);S=(Q(1),root(value(rs,Q(1))));assert S[1] and mul(rs,S,3) is None
    R=mul(rs,P,2*n+1);ext=[V[0]/p for V in [R,add(rs,R,S),add(rs,R,neg(S))]]
    six=(*abc,*ext)
    assert all(root(1+a*b) is not None for a,b in combinations(six,2))
    assert all(root(1+a*a) is not None for a in six[:2])
    return six
def wrap(t):return str(t)
PUBLISHED=[Q(30464,2223),Q(22815,5168),Q(361,7956),Q(85524782446417734784,49119640878715960913),Q(1109399105264038520087475,565847599498889841441728368),Q(1041549956821050484783754075,22270355431796012122144368)]
def route(six,with_halves):
    a,b=six[:2];out=[]
    for k in range(2,6):
        abc=(a,b,six[k]);rs=ec(abc);scale=prod(abc);P=Q(0),scale
        xs=[Q(0),*[v*scale for i,v in enumerate(six) if i!=k]]
        assert len(set(xs))==6 and all(root(value(rs,x)) is not None for x in xs)
        stats,hits=normalize(rs,xs)
        row=dict(k=k,A=list(map(str,abc)),source=stats,hits=hits)
        if with_halves:
            L=lcm(*(r.denominator for r in rs));t=Q(L*L);br=[t*r for r in rs]
            assert all(x.denominator==1 for x in br)
            S=Q(1),root(value(rs,Q(1)))
            hs=halves(rs,S);assert hs
            gens=[P,min(hs,key=lambda V:abs(V[0].numerator).bit_length()+V[0].denominator.bit_length())]
            for x in xs[1:]:
                T=(x,root(value(rs,x)));H=halves(rs,add(rs,T,neg(P)))
                assert H
                # All choices differ by rational 2-torsion; take the smallest coordinate height.
                gens.append(min(H,key=lambda V:abs(V[0].numerator).bit_length()+V[0].denominator.bit_length()))
            bb,cc,dd=br;F=[-bb*cc*dd,bb*cc+bb*dd+cc*dd,-sum(br),1]
            G=[[t*X,t*L*Y] for X,Y in gens]
            row['curve']=dict(F=list(map(str,F)),roots=list(map(str,br)),xs=[str(X) for X,Y in G],ys=[str(Y) for X,Y in G],raw=list(map(str,[t*x for x in xs])))
        out.append(row)
    return out
def main():
    v=Q(-119,128),Q(-135,169);abc=triple(*v);assert list(abc)==PUBLISHED[:3]
    cap=int(sys.argv[1]);deep=int(sys.argv[2]);seen=set()
    s=route(PUBLISHED,True)
    print(json.dumps(dict(id='paper',parameter=list(map(str,v)),six=list(map(str,PUBLISHED)),models=s),separators=(',',':')),flush=True)
    seen.add(tuple(sorted(PUBLISHED)))
    for n in range(cap+1):
        six=sext(abc,n)
        if len(set(six))!=6 or any(z==0 for z in six):continue
        if tuple(sorted(six)) in seen:
            print(json.dumps(dict(n=n,duplicate='paper or earlier n')));continue
        seen.add(tuple(sorted(six)))
        print(json.dumps(dict(n=n,positive=all(z>0 for z in six),six=list(map(str,six)),models=route(six,n<=deep)),separators=(',',':')),flush=True)
if __name__=='__main__':main()
