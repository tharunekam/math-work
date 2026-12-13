from itertools import product
from collections import Counter
from math import gcd, isqrt, prod
import json

POOLS = [[5,13,17,29],[13,17,29,37],[17,29,37,41],[29,37,41,53],
         [29,41,61,89],[37,53,73,97],[29,73,137,241],[41,89,197,397],
         [101,109,113,137],[29,37,41,53,61,73],[29,41,53,73,97,109],
         [29,37,53,89,137,197]]
UNITS = [(1,0),(0,1),(-1,0),(0,-1)]

def mul(z,w):
    x,y=z; a,b=w
    return x*a-y*b,x*b+y*a

def norm(z): return z[0]**2+z[1]**2

def gamma(p):
    for a in range(1,isqrt(p)+1):
        b=isqrt(p-a*a)
        if a*a+b*b==p: return a,b
    raise ValueError(p)

def choices(b,code):
    if b==2:
        return [0]+[(code>>(2*j))&3 for j in range(3)],[0]+[(code>>(6+j))&1 for j in range(3)]
    x=code+1; u=[0]; f=[0]
    for _ in range(2*b-1):
        x=(1664525*x+1013904223)%2**32
        u.append((x>>16)&3); f.append((x>>18)&1)
    return u,f

def sig(a,b):
    d=[x-y for x,y in zip(a,b)]
    return sum(x*x for x in d),tuple(d[j]*d[k] for j in range(len(d)) for k in range(j))

def run():
    results=[]; edges=0; witnesses=[]
    for ps in POOLS:
        b=len(ps)//2; P=prod(ps); A=[]; B=[]
        for t in product(product(range(3),range(2)),repeat=b):
            w=tuple(x for i,e in t for x in (i+e,i))
            (B if sum(e for i,e in t)%2 else A).append(w)
        n=len(A); assert len(B)==n
        ids={}; signatures=[]
        for a in A:
            row=[]
            for z in B:
                k=sig(a,z); row.append(ids.setdefault(k,len(ids)))
            signatures.append(row)
        generic=len(ids); assert generic==((15**b-(-5)**b)//4-3*b+1)
        hist=Counter(); pa=pb=exc=0; best=None
        cases=512 if b==2 else 128
        for code in range(cases):
            u,f=choices(b,code); gs=[(x,-y if flip else y) for (x,y),flip in zip(map(gamma,ps),f)]
            G=(1,0)
            for g in gs: G=mul(G,g)
            ws=[]
            for p,(x,y),unit in zip(ps,gs,u):
                h=mul(mul(G,(x,-y)),(x,-y))
                assert h[0]%p==h[1]%p==0
                ws.append(mul((h[0]//p,h[1]//p),UNITS[unit]))
            def point(w): return tuple(sum(d*z[j] for d,z in zip(w,ws)) for j in (0,1))
            AA=list(map(point,A)); BB=list(map(point,B))
            assert len(set(AA+BB))==2*n and max(map(norm,AA+BB))<P*P
            palette=set(); columns=[{} for _ in B]; g=0; am=bm=False; ma=n; mb=[0]*n; first=None
            for i,(x,y) in enumerate(AA):
                row={}; count=0
                for j,(a,z) in enumerate(BB):
                    L=(x-a)**2+(y-z)**2; s=signatures[i][j]; palette.add(L)
                    if g!=1: g=gcd(g,L)
                    if L==P: count+=1; mb[j]+=1
                    old=row.get(L)
                    if old is not None and old[0]!=s:
                        am=True
                        if first is None: first=('A',i,old[1],j,L)
                    else: row[L]=(s,j)
                    old=columns[j].get(L)
                    if old is not None and old[0]!=s:
                        bm=True
                        if first is None: first=('B',j,old[1],i,L)
                    else: columns[j][L]=(s,i)
                ma=min(ma,count)
            K=len(palette); assert K<=generic and g==1 and min(ma,min(mb))>=b
            hist[K]+=1; pa+=am; pb+=bm; exc+=K<generic
            if best is None or K<best['K']: best=dict(code=code,K=K,minA=ma,minB=min(mb))
            if first is not None:
                color,i,j,k,L=first
                pins,targets=(AA,BB) if color=='A' else (BB,AA)
                pw,tw=(A,B) if color=='A' else (B,A)
                assert norm(tuple(a-z for a,z in zip(pins[i],targets[j])))==L
                assert norm(tuple(a-z for a,z in zip(pins[i],targets[k])))==L
                assert sig(pw[i],tw[j])!=sig(pw[i],tw[k])
                witnesses.append(dict(ps=ps,code=code,color=color,pin=i,targets=[j,k],L=str(L),pin_point=pins[i],target_points=[targets[j],targets[k]],pin_word=pw[i],target_words=[tw[j],tw[k]]))
        edges+=cases*n*n
        results.append(dict(ps=ps,b=b,q=3,n=n,cases=cases,generic=generic,min=min(hist),exception=exc,pinA=pa,pinB=pb,hist=dict(hist),best=best))
    return dict(results=results,witnesses=witnesses,edges=edges)

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
