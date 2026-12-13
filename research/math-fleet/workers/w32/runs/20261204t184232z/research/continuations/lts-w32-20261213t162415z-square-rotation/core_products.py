from replay import mul,conj,norm,prod,sub,key,GAMMAS
from itertools import product
from collections import defaultdict, Counter
from math import gcd,isqrt
import json

# Find actual balanced common-radius cores by pruning distinct formal degrees.
def get_cores():
    G=prod(GAMMAS[:3]); P=norm(G)
    ws=[]
    for g in GAMMAS[:3]:
        z=mul(G,mul(conj(g),conj(g)));q=norm(g);ws.append(tuple(c//q for c in z))
    D=[d for d in product(range(-1,2),repeat=6) if any(d)]
    A=[d for d in D if sum(d)%2==0]; B=[d for d in D if sum(d)%2]
    def emb(d):
        ts=[mul(z,w) for z,w in zip(zip(d[::2],d[1::2]),ws)]
        return tuple(sum(t[i] for t in ts) for i in range(2))
    pts=list(map(emb,A+B)); words=A+B; n=len(A); labels=defaultdict(list)
    for i in range(n):
        for j in range(n,2*n):
            d=tuple(a-b for a,b in zip(words[i],words[j]))
            labels[norm(sub(pts[i],pts[j]))].append((i,j,key(d)))
    cores={}
    for L,edges in labels.items():
        by=defaultdict(list)
        for i,j,k in edges:
            by[i].append((j,k));by[j].append((i,k))
        alive=set(by)
        while True:
            dead={i for i in alive if len({k for j,k in by[i] if j in alive})<2}
            if not dead: break
            alive-=dead
        a=sorted(i for i in alive if i<n); b=sorted(i for i in alive if i>=n)
        if a and b:
            assert len(a)==len(b)
            ca=[pts[i] for i in a];cb=[pts[i] for i in b]
            d0={sub(x,y) for C in (ca,cb) for x in C for y in C}
            d1={sub(x,y) for C,E in ((ca,cb),(cb,ca)) for x in C for y in E}
            assert not d0&d1
            K=len({norm(d) for d in d1}); g=gcd(*(norm(d) for d in d1))
            cores[L]={'n':len(a),'K':K,'gcd':g,'D0':len(d0),'D1':len(d1),'radius2':max(map(norm,ca+cb)),
                      'A':ca,'B':cb,'Awords':[words[i] for i in a],'Bwords':[words[i] for i in b]}
    return cores

def isprime(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%d for d in range(3,isqrt(n)+1,2))
def gaussian_prime_after(x):
    p=x+((1-x)%4)
    while True:
        if isprime(p):
            for a in range(1,isqrt(p)+1):
                b=isqrt(p-a*a)
                if b>0 and a*a+b*b==p:return (a,b)
            raise AssertionError(p)
        p+=4

def trial(core,L,b,mode):
    S=core['A']+core['B']; m=len(S); half=m//2
    # Choose each prime larger than every possible difference-of-differences norm.
    cutoff=16*core['radius2']+1; gs=[]
    for j in range(b):
        g=gaussian_prime_after(cutoff); gs.append(g if j%2==0 else conj(g))
        cutoff=norm(g)+(4 if mode=='near' else (j+2)*1000000)
    G=prod(gs); P=norm(G)
    ws=[mul(prod(g for j,g in enumerate(gs) if j!=i),conj(gs[i])) for i in range(b)]
    def emb(word):
        ts=[mul(z,w) for z,w in zip(word,ws)]
        return tuple(sum(t[i] for t in ts) for i in range(2))
    A=[];B=[]
    for inds in product(range(m),repeat=b):
        (B if sum(i>=half for i in inds)%2 else A).append(emb([S[i] for i in inds]))
    n=len(A);assert n==len(B) and len(set(A+B))==2*n
    radius2=max(map(norm,A+B));assert radius2<P*P
    # Enumerate ALL mixed edges, not just within-group pairs.
    palette=set();minunit=[n,n];maxunit=[0,0];countsB=Counter()
    for a in A:
        count=0
        for j,y in enumerate(B):
            d=norm(sub(a,y));palette.add(d)
            if d==L*P:count+=1;countsB[j]+=1
        minunit[0]=min(minunit[0],count);maxunit[0]=max(maxunit[0],count)
    minunit[1]=min(countsB[j] for j in range(n));maxunit[1]=max(countsB[j] for j in range(n))
    assert min(minunit)>=2*b
    g=gcd(*palette);assert g==1
    # Independently enumerate the attained mixed difference vectors via local parity.
    d0={sub(x,y) for C in (core['A'],core['B']) for x in C for y in C}
    d1={sub(x,y) for C,E in ((core['A'],core['B']),(core['B'],core['A'])) for x in C for y in E}
    vcount=((len(d0)+len(d1))**b-(len(d0)-len(d1))**b)//2
    # Exact replay for moderate vector products.
    checked=False
    if vcount<=3000000:
        vset=set(); vp=set(); choices=[(0,z) for z in d0]+[(1,z) for z in d1]
        for dd in product(choices,repeat=b):
            if sum(d[0] for d in dd)%2:
                v=emb([d[1] for d in dd]);vset.add(v);vp.add(norm(v))
        assert len(vset)==vcount and vp==palette;checked=True
    side=isqrt(2*n)+1; aa=[];bb=[]
    for x in range(side):
        for y in range(side):(bb if (x+y)%2 else aa).append((x,y))
    aa=aa[:n];bb=bb[:n]
    gridK=len({norm(sub(x,y)) for x in aa for y in bb})
    return {'seed_L':L,'seed_n':half,'b':b,'mode':mode,'n':n,'P':str(P),'primes':[norm(g) for g in gs],
            'radius2':str(radius2),'K':len(palette),'gridK':gridK,'gcd':g,'min_selected':minunit,'max_selected':maxunit,
            'V':vcount,'vector_replay':checked,'edges':n*n}

def main():
    cores=get_cores(); assert len(cores)==7
    rows=[]
    # 96-point and 64-point cores use all mixed edges once; smaller primitive cores in two regimes.
    for L,b,mode in [(10309,2,'near'),(32045,2,'near'),(12665,2,'near'),(12665,2,'separated'),(5065,2,'near'),(5065,2,'separated')]:
        rows.append(trial(cores[L],L,b,mode))
    out={'cores':cores,'products':rows}
    print(json.dumps(out,separators=(',',':')))
if __name__=='__main__':main()
