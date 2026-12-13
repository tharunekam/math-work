from itertools import product
from math import gcd, isqrt
import json

POOLS = {
    'small': [[p] for p in (17,29,37,41,53,61,73,89)],
    'separated': [[p] for p in (17,29,101,109,1009,1013,10009,10037)],
    'blocks': [[17,29],[37,41],[101,109],[137,149],[1009,1013],[1021,1033],[10009,10037],[10061,10069]],
}
C = {'line': ((0,0),(1,0),(2,0)), 'triangle': ((0,0),(1,0),(0,1))}
MASK=(1<<64)-1

def mul(a,b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def norm(a): return a[0]*a[0]+a[1]*a[1]
def split(p):
    assert p>16 and p%4==1 and all(p%d for d in range(2,isqrt(p)+1))
    for x in range(1,isqrt(p)+1):
        y=isqrt(p-x*x)
        if x*x+y*y==p: return x,y
    raise ValueError(p)
def make(pool,b,alphabet):
    blocks=POOLS[pool][:2*b]
    assert len(set(sum(blocks,[])))==len(sum(blocks,[]))
    gamma=[]
    for ps in blocks:
        g=(1,0)
        for p in ps: g=mul(g,split(p))
        gamma.append(g)
    weights=[]
    for j,g in enumerate(gamma):
        w=(g[0],-g[1])
        for l,h in enumerate(gamma):
            if l!=j: w=mul(w,h)
        weights.append(mul(w,((1,0),(0,1),(-1,0),(0,-1))[j%4]))
    P=norm(weights[0]); assert all(norm(w)==P for w in weights)
    local=[(a,c,int((c-a)%3==2)) for a in range(3) for c in range(3) if a!=c]
    A=[]; B=[]
    for word in product(local,repeat=b):
        x=y=parity=0
        for j,(a,c,bit) in enumerate(word):
            for k,i in ((2*j,a),(2*j+1,c)):
                u,v=mul(weights[k],C[alphabet][i]); x+=u; y+=v
            parity^=bit
        (B if parity else A).append((x,y))
    assert len(set(A+B))==len(A+B) and len(A)==len(B)==6**b//2
    return A,B,P,blocks

def summary(D):
    g=0; s=t=0
    for d in D: g=gcd(g,d); s=(s+d)&MASK; t=(t+d*d)&MASK
    return [len(D),g,str(s),str(t)]
def palette(A,B,P=None):
    D=set(); mA=[]; mB=[0]*len(B); V=set() if P is not None else None
    for a in A:
        cnt=0
        for i,c in enumerate(B):
            x=a[0]-c[0]; y=a[1]-c[1]; d=x*x+y*y; D.add(d)
            if V is not None:
                V.add((x,y) if x>0 or (x==0 and y>=0) else (-x,-y))
                if d==P: cnt+=1; mB[i]+=1
        if V is not None: mA.append(cnt)
    assert 0 not in D
    return (summary(D),len(V)*2,min(mA),min(mB)) if V is not None else summary(D)

def run():
    rows=[]
    for pool in POOLS:
        for alphabet in C:
            for b in range(1,4 if pool=='blocks' else 5):
                A,B,P,blocks=make(pool,b,alphabet); n=len(A)
                q,V,a,bmin=palette(A,B,P)
                expected=((19 if alphabet=='line' else 31)**b-(-5)**b)//2
                assert V==expected and q[1]==1 and min(a,bmin)>=b
                U=sorted(A+B); control=palette(U[:n],U[n:])
                gridA=[(i%2,i//2) for i in range(n)] # not used: compact square below
                width=isqrt(2*n-1)+1
                grid=[(i%width,i//width) for i in range(2*n)]
                ga=[x for x in grid if sum(x)%2==0]; gb=[x for x in grid if sum(x)%2==1]
                if len(ga)!=n: ga,gb=grid[:n],grid[n:]
                G=palette(ga,gb)
                assert max(map(norm,A+B))<P*P
                rows.append([pool,alphabet,b,n,str(P),q,V,a,bmin,control,G])
    return rows
if __name__=='__main__': print(json.dumps(run(),separators=(',',':')))
