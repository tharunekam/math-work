"""Research-only independent Cartesian replay of lifted-corner experiments.
All labels are exact integer squared distances. No floating arithmetic.
"""
from itertools import product, combinations
from collections import Counter, defaultdict
from math import gcd, prod, isqrt
import json

def mul(z,w):
    a,b=z; c,d=w
    return a*c-b*d,a*d+b*c

def add(z,w): return z[0]+w[0],z[1]+w[1]
def conj(z): return z[0],-z[1]
def power(z,k):
    w=(1,0)
    for _ in range(k): w=mul(w,z)
    return w

def rep(p):
    for a in range(1,isqrt(p)+1):
        b=isqrt(p-a*a)
        if b and a*a+b*b==p: return a,b
    raise ValueError(p)

def nrm(z): return z[0]*z[0]+z[1]*z[1]
def ds(a,b): return (a[0]-b[0])**2+(a[1]-b[1])**2

def crt(vals,mods):
    x=0; q=1
    for v,m in zip(vals,mods):
        x+=q*((v-x)*pow(q,-1,m)%m); q*=m
    return x-q if 2*x>q else x

state=933217

def draw(p,m):
    global state
    while True:
        state=48271*state%2147483647
        z=1+state%(m-1)
        if gcd(z,p)==1: return z

specs=[[(5,1),(13,1)],[(5,2),(13,2),(101,2)],[(17,2),(29,2),(401,2),(409,2)],[(5,2),(13,2),(17,2),(101,2),(109,2)],[(13,2),(17,2),(29,2),(101,2),(109,2),(113,2)],[(17,2),(29,2),(37,2),(101,2),(109,2),(113,2),(137,2)],[(101,2),(109,2),(113,2),(137,2),(401,2),(409,2),(421,2),(433,2)]]
sharp_specs=[[(5,1,0,0)],[(13,2,1,0)],[(5,2,0,1),(101,1,2,0)],[(17,2,1,2),(29,1,0,1),(401,2,2,0)],[(5,3,2,1),(13,2,0,2),(109,2,1,0)]]

def mask(spec,kind):
    mods=[p**k for p,k in spec]; M=prod(mods)
    gs=[power(rep(p),k) for p,k in spec]
    roots=[-a*pow(b,-1,m)%m for (a,b),m in zip(gs,mods)]
    ga=[draw(p,m) for (p,_),m in zip(spec,mods)]; gb=[draw(p,m) for (p,_),m in zip(spec,mods)]
    A=[]; B=[]
    for signs in product([-1,1],repeat=len(spec)):
        if kind.startswith('random'):
            for color,points in [(1,A),(-1,B)]:
                xs=[(s*u+color*s*v)*pow(2,-1,m)%m for s,u,v,m in zip(signs,ga,gb,mods)]
                ys=[(s*u-color*s*v)*pow(2*i,-1,m)%m for s,u,v,i,m in zip(signs,ga,gb,roots,mods)]
                points.append((crt(xs,mods),crt(ys,mods)))
        else:
            aa=[]; bb=[]
            for j,(s,(a,b),m) in enumerate(zip(signs,gs,mods)):
                wa=s*(M//m)*a; wb=s*(M//m)*b
                if kind=='alternating' and j%2: aa.append((0,wa));bb.append((-wb,0))
                else: aa.append((wa,0));bb.append((0,wb))
            A.append(tuple(map(sum,zip(*aa))));B.append(tuple(map(sum,zip(*bb))))
    if kind=='random-lifts':
        def lift(z):
            j=0 if abs(z[0])>=abs(z[1]) else 1
            w=list(z);w[j]+= -M if w[j]>0 else M
            return tuple(w)
        A += list(map(lift,A));B += list(map(lift,B))
    return A,B,M,M

def sharp(spec,parity):
    E=prod(p**h for p,h,r,s in spec);C=prod(p**(r+s) for p,h,r,s in spec)
    g=l=(1,0)
    for p,h,r,s in spec:
        z=rep(p);g=mul(g,power(z,h));l=mul(l,mul(power(z,r),power(conj(z),s)))
    b,bp=(mul(g,(1,E)),mul(g,(1,-E))) if not parity else (mul(g,(1,E-1)),mul(g,(1-E,-1)))
    c=conj(g);A=[(0,0),add(b,c),(E,0)];B=[b,bp,c]
    A=[mul(l,z) for z in A];B=[mul(l,z) for z in B]
    assert ds(B[0],B[1])==(2 if parity else 4)*C*E**3
    return A,B,C*E,E

def valuation(x,p,k):
    v=0
    while v<k and x%p==0: x//=p;v+=1
    return v

def check(A,B,M,E,spec):
    assert len(A)==len(B) and len(set(A+B))==len(A)+len(B)
    local=[]
    for p,k in spec:
        m=p**k; a,b=power(rep(p),k);root=-a*pow(b,-1,m)%m
        X=lambda z:z[0]+root*z[1]
        Y=lambda z:z[0]-root*z[1]
        r=min(valuation(X(a)-X(b),p,k) for a in A for b in B)
        s=min(valuation(Y(a)-Y(b),p,k) for a in A for b in B)
        h=k-r-s;assert h>0
        tag=lambda z:(X(z)%p**(k-s),Y(z)%p**(k-r))
        a=list(map(tag,A));b=list(map(tag,B));u=list(set(a));v=set(b)
        assert len(u)==len(v)==2 and v=={(u[0][0],u[1][1]),(u[1][0],u[0][1])}
        local.append((p**h,a,b))
    assert prod(e for e,_,_ in local)==E
    # Independently enumerate ordered edges and both orientations of pin fibers.
    matrix=[[ds(a,b) for b in B] for a in A]
    labels={v for row in matrix for v in row}
    assert all(v>0 and v%M==0 for v in labels)
    maximum=[];minimum=[];pairs=[];same=[]
    for color,T,rows in [(2,B,matrix),(1,A,list(zip(*matrix)))]:
        mx=0;mn=len(T);cp=sp=0
        for row in rows:
            groups=defaultdict(list)
            for j,v in enumerate(row):groups[v].append(j)
            mx=max(mx,max(map(len,groups.values())));mn=min(mn,len(groups))
            for group in groups.values():
                for i,j in combinations(group,2):
                    D=prod(t[0] for t in local if t[color][i]!=t[color][j]);d=ds(T[i],T[j])
                    assert d%(2*M*E**2//D**3)==0
                    cp+=1;sp+=D==1
        maximum.append(mx);minimum.append(mn);pairs.append(cp);same.append(sp)
    return [len(A),len(labels),maximum,minimum,pairs,same,max(map(nrm,A+B))<M*E]

def main():
    rows=[]
    for spec in specs:
        for kind in ['axial','alternating','random','random-lifts']:
            row=check(*mask(spec,kind),spec);rows.append([kind,*row])
    for parity in [False,True]:
        for spec in sharp_specs:
            row=check(*sharp(spec,parity),[(p,h+r+s) for p,h,r,s in spec]);rows.append(['sharp2' if parity else 'sharp',*row])
    for j,r in enumerate(rows[:28]):
        kind,n,K,*_=r
        expect=n*n//4 if kind in ['axial','alternating'] else n*n//2 if kind=='random' else [24,104,448,1808,7176,28676,114688][j//4]
        assert K==expect
    assert all(r[2]==6 for r in rows[28:33])
    assert sum(sum(r[5]) for r in rows[:33])==87385
    assert sum(r[1]**2 for r in rows[:33])==611677
    assert all(r[-1] for r in rows[:28])
    print(json.dumps({'rows':rows,'original_edges':sum(r[1]**2 for r in rows[:33]),'original_weighted_checks':sum(sum(r[5]) for r in rows[:33]),'new_sharp_edges':sum(r[1]**2 for r in rows[33:]),'new_sharp_checks':sum(sum(r[5]) for r in rows[33:])},separators=(',',':')))

if __name__=='__main__':main()
