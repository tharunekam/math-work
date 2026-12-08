"""Reconstruct the degree-(3,1) contact condition independently over finite fields."""
import argparse
import hashlib
import itertools
import json
import math
from fractions import Fraction as F
from pathlib import Path
from pade_exact import divide,ev,hermite,model,monic,mul,plus,rational_roots

def determinant(rows,p):
    A=[r[:] for r in rows];det=1
    for j in range(len(A)):
        pivot=next((i for i in range(j,len(A)) if A[i][j]%p),None)
        if pivot is None:return 0
        if pivot!=j:A[pivot],A[j]=A[j],A[pivot];det=-det
        v=A[j][j]%p;det=det*v%p;inverse=pow(v,-1,p)
        for i in range(j+1,len(A)):
            s=A[i][j]*inverse%p
            for k in range(j+1,len(A)):A[i][k]=(A[i][k]-s*A[j][k])%p
    return det

def specialized_norm(t,c,m,p,C,roots):
    indices=[(i,k) for i in range(4) for k in range(m[i])];jets=[]
    for i,a in enumerate(t):
        # Coefficients of f(a+X), to degree at most two.
        A=[1,0,0]
        for b in [*c,C]:
            v=(a+b)%p;A=[A[0]*v%p,(A[0]+A[1]*v)%p,(A[1]+A[2]*v)%p]
        y=roots[A[0]];j=[y]
        if m[i]>1:
            if not y:return 0
            d=pow(2*y,-1,p);j.append(A[1]*d%p)
            if m[i]>2:j.append((A[2]-j[1]**2)*d%p)
        jets.append(j)
    val=1
    for flags in itertools.product((1,-1),repeat=3):
        signs=(*flags,1);A=[]
        for i,k in indices:
            z=t[i]%p;y=jets[i][k]*signs[i];prev=jets[i][k-1]*signs[i] if k else 0
            A.append([(math.comb(h,k)*pow(z,h-k,p))%p if h>=k else 0 for h in range(4)]+[y%p,(z*y+prev)%p])
        val=val*determinant(A,p)%p
    L=math.prod(pow((C+x)%p,n-1,p) for x,n in zip(t,m))%p
    return val*pow(L,16,p)%p

def rational_graph():
    # Two patterns of six Hermite contacts on a monic quintic, planted directly via an identity.
    planted=[]
    for m in [[3,1,1,1],[2,1,2,1]]:
        t=list(map(F,[1,4,9,16]));idx=[i for i in range(4) for k in range(m[i])]
        U=monic([t[i] for i in idx]);L=mul(U,[F(-25),1]);g0=F(math.isqrt(-int(L[0])))
        assert g0*g0==-L[0]
        G=[g0,-L[1]/(2*g0),F(1),F(1)];f,rem=divide(plus(L,mul(G,G)),[0,0,1]);assert not rem and len(f)==6
        # Compute signed Taylor data directly from G/x by multiplying by x.
        jets=[]
        for i,a in enumerate(t):
            row=[]
            for k in range(m[i]):
                numerator=sum(math.comb(h,k)*b*a**(h-k) for h,b in enumerate(G) if h>=k)
                row.append((numerator-(row[-1] if k else 0))/a)
            assert row[0]**2==ev(f,a);jets.append(row)
        V=hermite(t,idx,jets);assert V[5] and V[5]*V[3]-V[5]**2*U[4]+U[5]*V[4]*V[5]-V[4]**2==0
        H=[U[5]-V[4]/V[5],F(1)];assert H==[0,1];_,gg=divide(mul(H,V),U);assert gg==G
        res,rem=divide(plus(mul(f,mul(H,H)),mul(G,G),-1),U);assert not rem and res==[F(-25),1]
        planted.append(dict(m=m,nodes=list(map(str,t)),residual=25,curve=list(map(str,f)),numerator=list(map(str,G)),denominator=['0','1']))
    P=[1];expected=[F(-19,37),F(4,9),F(-1701,23),F(53,31)]
    for z in expected+[expected[0]]:P=mul(P,[-z.numerator,z.denominator])
    P=mul(P,[1,0,1]);R,_=rational_roots(P,[]);assert R==set(expected)
    return planted

def main():
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('--source',type=Path,nargs='+',required=True);cli.add_argument('--out',type=Path,required=True);o=cli.parse_args()
    raw=hashlib.sha256();checked=0;total=0;planted=rational_graph()
    primes=[q for q in range(1009,3000) if all(q%d for d in range(2,math.isqrt(q)+1))]
    for src in o.source:
        source=json.loads(src.read_bytes());ex=json.loads(src.with_name(src.stem+'-exact.json').read_bytes())
        for row,record in zip(source['unresolved'],ex['records'],strict=True):
            _,origin,ts,cs,extra=row;sc=record[1];t=[int(F(v)*sc) for v in ts];c=[int(F(v)*sc) for v in cs];m=[1]*4
            for j in extra:m[j]+=1
            P,_,_=model(t,c,m)
            for p in primes:
                tt=[a%p for a in t];cc=[a%p for a in c]
                if len(set(tt))!=4 or len(set(cc))!=4 or any((a+b)%p==0 and a+b!=0 for a in t for b in c):continue
                roots={i*i%p:i for i in range(p)};a=[];T=set()
                for C in range(p):
                    if not all((C+z)%p in roots and (C+z)%p for z in t):continue
                    e=ev([u%p for u in P],C)%p;q=specialized_norm(t,c,m,p,C,roots)
                    assert bool(e)==bool(q),(origin,m,p,C)
                    if e:a.append([C,e,q]);T.add(q*pow(e,-1,p)%p)
                    if len(a)>=3:break
                if len(a)==3:
                    assert len(T)==1,(origin,m,p,a);raw.update(json.dumps([origin,m,p,a],separators=(',',':')).encode()+b'\n');total+=3;checked+=1;break
            else:raise RuntimeError(('no good comparison prime',origin,m))
    out=dict(global_cases=checked,nonzero_modular_norm_comparisons=total,stream_sha256=raw.hexdigest(),planted_degree_31_quotients=planted);o.out.write_text(json.dumps(out,indent=2)+'\n');print(checked,total,raw.hexdigest(),flush=True)
if __name__=='__main__': main()
