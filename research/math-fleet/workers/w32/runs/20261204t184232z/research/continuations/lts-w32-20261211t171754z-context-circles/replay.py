"""Independent Cartesian replay."""
import json
from itertools import product
from math import gcd,isqrt
from collections import Counter,defaultdict
def mul(z,w):
    x,y=z;a,b=w
    return x*a-y*b,x*b+y*a
def norm(z):return z[0]**2+z[1]**2
def prime(n):return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def choose_rows():
    contexts=[((1,2),(3,2)),((1,4),(5,2))]
    used={norm(f) for c in contexts for f in c};groups=[]
    for u,w in contexts:
        group=[]
        for a in range(1,301,2):
            for b in range(2,2000,2):
                p=(a,b);x,y=mul(u,p);c,d=mul((2*a-x,-2*b-y),(w[0],-w[1]));den=norm(w)
                if c%den or d%den:continue
                v=c//den,d//den;r,s=norm(p),norm(v)
                if r==s or r in used or s in used or not prime(r) or not prime(s):continue
                group.append((p,v));used.update((r,s))
                if len(group)==4:break
            if len(group)==4:break
        assert len(group)==4
        groups.append(group)
    return contexts,groups
def run(L,control,contexts,groups):
    rows=[(p,v,j) for j,g in enumerate(groups) for p,v in g[:L//2]]
    rows=[(p,(v[0],-v[1]) if control and i%2==0 else v,j) for i,(p,v,j) in enumerate(rows)]
    rows += [(p,v,j) for j,(p,v) in enumerate(contexts)]
    used={norm(z) for p,v,j in rows for z in (p,v)};candidate=1009
    def fresh():
        nonlocal candidate
        while True:
            p=candidate;candidate+=4
            if p in used or not prime(p):continue
            for a in range(1,isqrt(p)+1,2):
                b=isqrt(p-a*a)
                if b>0 and b%2==0 and a*a+b*b==p:
                    used.add(p);return a,b
    rows=[(p,v,fresh(),j) for p,v,j in rows];tail=[fresh() for _ in range(3)]
    Q=1
    for f in [f for row in rows for f in row[:3]]+tail:Q*=norm(f)
    def point(t,a,sign):
        z=(1,0)
        for i,row in enumerate(rows):
            for k,f in enumerate(row[:3]):
                if k==(t>>i)&1:f=(norm(f),0)
                elif (a&(k+1)).bit_count()%2:f=(f[0],-f[1])
                z=mul(z,f)
        for k,f in enumerate(tail):
            if (a&(k+1)).bit_count()%2:f=(f[0],-f[1])
            z=mul(z,f)
        assert z[0]%2 and not z[1]%2
        return (sign*z[0]-1)//2,sign*z[1]//2
    types=[[t for t in range(1<<(L+2)) if (t&((1<<L)-1)).bit_count()%2==c and (t>>L).bit_count()%2==c] for c in range(2)]
    sets=[[point(t,a,1-2*c) for t in types[c] for a in range(4)] for c in range(2)]
    n=len(sets[0]);assert len(sets[1])==n and len(set(sets[0]+sets[1]))==2*n
    def D(a,b):return (a[0]-b[0])**2+(a[1]-b[1])**2
    palette=set();rev=[set() for _ in range(n)];minA=n;G=0
    for a in sets[0]:
        pin=set()
        for j,b in enumerate(sets[1]):
            d=D(a,b);assert d>0
            pin.add(d);rev[j].add(d);palette.add(d)
            if G!=1:G=gcd(G,d)
        minA=min(minA,len(pin))
    maps=[dict(zip(ts,s[::4])) for ts,s in zip(types,sets)]
    hist=[Counter(),Counter()];pins=[defaultdict(Counter),defaultdict(Counter)];E=0
    for t in types[0]:
        for i,row in enumerate(rows[:L]):
            j=row[3];k=L+j
            if ((t>>i)^(t>>k))&1:continue
            s=t^(1<<i)^(1<<k);d=D(maps[0][t],maps[1][s]);assert d in palette
            hist[j][d]+=1;pins[0][t][d]+=1;pins[1][s][d]+=1;E+=1
            if not control:
                f=Q*norm(row[0])
                for h,r in enumerate(rows):
                    if h!=i and h!=k:f*=norm(r[(t>>h)&1])
                assert d==f
    return dict(L=L,control=control,n=n,gcd=str(G),palette=len(palette),minA=minA,minB=min(map(len,rev)),edges=E,selectedByContext=list(map(len,hist)),selectedPalette=len(set(hist[0])|set(hist[1])),maxPins=[max(max(h.values()) for h in pin.values()) for pin in pins],pinMultiplicity=[sum(max(h.values())>=2 for h in pin.values()) for pin in pins],completeEdges=n*n)
if __name__=='__main__':
    contexts,groups=choose_rows()
    print(json.dumps([run(L,c,contexts,groups) for L,c in product([4,6,8],[False,True])],indent=2))
