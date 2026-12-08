import math,itertools,json,random
from collections import defaultdict
W=360360; L=2*W; J=24; S={1,2,3,4,5,6,8,9,10,12,18,20,24}
def prime(n):return n>=2 and all(n%i for i in range(2,math.isqrt(n)+1))
P=[p for p in range(14,L+2) if L%(p-1)==0 and prime(p)]
SMALL=[p for p in P if p<=J]; LARGE=[p for p in P if p>J]
assert len(P)==75 and SMALL==[17,19,23]
def tau(n):return sum(1+(i*i!=n) for i in range(1,math.isqrt(n)+1) if n%i==0)
C=[len(P)]+[((j+2)//(2*tau(math.gcd(j,W)))).bit_length()-1 for j in range(1,J+1)]+[len(P)]
assert min(C)>=0 and C[14]==C[15]==1

def previous(a,d):
    M=[];A=[];B=[];H={7:[],11:[],13:[],21:[]}
    for p in P:
        x=pow(a,d,p)
        if not x:return None
        f0=any((x-1-j)%p==0 for j in S); f1=any((x-2-j)%p==0 for j in S)
        if f0 and f1:return None
        if x==15%p:A.append(p)
        elif x==17%p:B.append(p)
        elif f0:M.append(p)
        if p>24:
            for k,xs in [(7,(8,9)),(11,(12,13)),(13,(14,)),(21,(22,))]:
                if x in xs:H[k].append(p)
    cost=len(M)+max(0,len(A)-1)+max(0,len(B)-1)
    if cost>d or any(len(H[k])>1 for k in (7,11,21)) or len(H[13])+max(0,sum(p>24 for p in A)-1)>1:return None
    return dict(mandatory=M,A14=A,A16=B,forced_hits=H,cost=cost)

def greedy(a,d,ps=P,J=24):
    # exact projection for all shifts 1..J; large p have adjacent targets only
    caps=[len(ps)]+[((j+2)//(2*tau(math.gcd(j,W)))).bit_length()-1 for j in range(1,J+1)]+[len(ps)]
    small=[p for p in ps if p<=J+1];large=[p for p in ps if p>J+1]
    if any(a%p==0 for p in ps):return None
    edges=[[] for _ in range(J+1)]
    for p in large:
        x=pow(a,d,p)
        if 2<=x<=J+2:edges[x-2].append(p)
    best=None
    for bits in itertools.product((0,1),repeat=len(small)):
        c=caps[:]; chosen=[p for p,b in zip(small,bits) if b]
        for p,b in zip(small,bits):
            z=(pow(a,d,p)-1-b)%p
            for j in range(1,J+1):
                if j%p==z:c[j]-=1
        if min(c)<0:continue
        for j in range(J,-1,-1):
            left=max(0,len(edges[j])-c[j+1]);c[j]-=left
            if c[j]<0:break
            chosen.extend(edges[j][:left])
        else:
            if best is None or len(chosen)<len(best):best=chosen
    return best

def brute(a,d,ps,J=24):
    if any(a%p==0 for p in ps):return None
    best=None
    for b in itertools.product((0,1),repeat=len(ps)):
        cost=sum(b)
        if best is not None and cost>=best:continue
        if all(2*tau(math.gcd(W,j))*2**sum((pow(a,d,p)-1-t-j)%p==0 for p,t in zip(ps,b))<=j+2 for j in range(1,J+1)):best=cost
    return best

def seed():
    m=29*31*37; k0=(15*pow(L,-1,m))%m
    for k in range(200000):
        a=1+L*(k0+m*k)
        info=previous(a,1)
        if info is not None and prime(a):
            assert greedy(a,1) is None
            # realize prior admissibility: choose mandatory plus all but one A14/A16, prefer absent large
            chosen=info['mandatory']+sorted(info['A14'],reverse=True)[1:]+info['A16'][1:]
            assert len(chosen)<=1
            if not chosen:chosen=[next(p for p in range(180183,181000,2) if prime(p) and p not in P)]
            return dict(ell=a,k=k,trial_bound=math.isqrt(a),previous=info,base=chosen[0],forced_14_15=[p for p in LARGE if a%p==16])
    raise RuntimeError('not found')

def count(d,add):
    # Exact count for OLD projection plus the necessary 14/15 edge count <=2.
    dp={(0,0,0):1}
    for p in reversed(P):
        hist=defaultdict(int);g=math.gcd(d,p-1)
        for x in range(1,p):
            if pow(x,(p-1)//g,p)!=1:continue
            f0=any((x-1-j)%p==0 for j in S); f1=any((x-2-j)%p==0 for j in S)
            if f0 and f1:continue
            if x==15%p:t='A'
            elif x==17%p:t='B'
            else:
                b=0
                if p>24:
                    for xs,bit in [((8,9),4),((12,13),8),((14,),16),((22,),32)]:
                        if x in xs:b=bit
                t=(int(f0),b)
            hist[t,int(add and p>24 and x==16)]+=g
        nxt=defaultdict(int)
        for (cost,mask,h),v in dp.items():
            for (t,inc),w in hist.items():
                if t=='A':dc=int(bool(mask&1)); b=1 if not dc else (16 if p>24 else 0)
                elif t=='B':dc=int(bool(mask&2)); b=2 if not dc else 0
                else:dc,b=t
                if cost+dc<=d and not mask&b and h+inc<=2:nxt[cost+dc,mask|b,h+inc]+=v*w
        dp=nxt
    return sum(dp.values())

if __name__=='__main__':
    # Exhaustive small subsets, deterministic varied data; independent brute state enumeration.
    rng=random.Random(647); tests=0
    for _ in range(400):
        ps=sorted(rng.sample(P,7));a=rng.randrange(180182,10000000);d=rng.randrange(1,6)
        g=greedy(a,d,ps);b=brute(a,d,ps)
        assert (None if g is None else len(g))==b,(a,d,ps,g,b)
        tests+=1
    rows=[]
    for d in range(1,5):
        a=count(d,False);b=count(d,True);rows.append(dict(d=d,prior=str(a),after=str(b),excluded=str(a-b)))
    print(json.dumps(dict(P=P,capacity=C[1:-1],seed=seed(),rows=rows,brute_tests=tests),sort_keys=True,separators=(',',':')))
