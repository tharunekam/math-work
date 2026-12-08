import json,math
from collections import defaultdict
W=360360; L=2*W
S={1,2,3,4,5,6,8,9,10,12,18,20,24}
def prime(n):
    return n>=2 and all(n%i for i in range(2,math.isqrt(n)+1))
P=sorted((p for p in range(14,L+2) if L%(p-1)==0 and prime(p)),reverse=True)
assert len(P)==75

def tag(p,x):
    f0=any((x-1-j)%p==0 for j in S)
    f1=any((x-2-j)%p==0 for j in S)
    if f0 and f1: return None
    if x==15%p: assert not f0 and not f1; return 'A'
    if x==17%p: assert not f0 and not f1; return 'B'
    if p>24:
        for xs,bit in [((8,9),4),((12,13),8),((14,),16),((22,),32)]:
            if x in xs:
                assert f0 != f1
                return (int(f0),bit)
    return (int(f0),0)

def count(d,extended):
    dp={(0,0):1}
    for p in P:
        hist=defaultdict(int)
        g=math.gcd(d,p-1)
        exceptional={((j+k)%p) for j in S for k in (1,2)} | {15%p,17%p,8%p,9%p,12%p,13%p,14%p,22%p}
        hist[(0,0)]=p-1
        for x in exceptional-{0}:
            if pow(x,(p-1)//g,p)!=1: continue
            hist[(0,0)]-=g
            t=tag(p,x)
            if t is not None:hist[t]+=g
        nxt=defaultdict(int)
        for (cost,mask),v in dp.items():
            for t,w in hist.items():
                if t=='A':
                    dc=int(bool(mask&1)); b=1 if not dc else (16 if extended and p>24 else 0)
                elif t=='B':
                    dc=int(bool(mask&2)); b=2 if not dc else 0
                else:
                    dc,b=t
                    if not extended:b=0
                if cost+dc<=d and not mask&b:
                    nxt[cost+dc,mask|b]+=v*w
        dp=nxt
    return sum(dp.values())

def inspect(a,d=1):
    mandatory=[]; aa=[];bb=[];double=[];hits={7:[],11:[],13:[],21:[]}
    for p in P:
        x=pow(a,d,p);t=tag(p,x)
        if x==0: return None
        if t is None:double.append(p)
        elif t=='A':aa.append(p)
        elif t=='B':bb.append(p)
        else:
            if t[0]: mandatory.append(p)
            if t[1]:hits[{4:7,8:11,16:13,32:21}[t[1]]].append(p)
    if double or len(mandatory)+max(0,len(aa)-1)+max(0,len(bb)-1)>d:return None
    return {'mandatory':mandatory,'A14':aa,'A16':bb,'forced_hits':hits}

def seed():
    # ell=1 mod L, ell=8 mod31,37; only need find a prime matching earlier projection.
    M=31*37; a=(7*pow(L,-1,M))%M
    for k in range(200000):
        ell=1+L*(a+M*k)
        if ell<=max(P):continue
        info=inspect(ell)
        if info is not None and prime(ell):
            assert len(info['forced_hits'][7])>=2
            return {'ell':ell,'trial_bound':math.isqrt(ell),'k':k,**info}
    raise RuntimeError('no seed')
if __name__=='__main__':
    rows=[]
    for d in range(1,9):
        a=count(d,False);b=count(d,True);rows.append({'d':d,'prior':str(a),'new':str(b),'excluded':str(a-b)})
    print(json.dumps({'P':len(P),'total':str(math.prod(p-1 for p in P)),'rows':rows,'seed':seed()},separators=(',',':'),sort_keys=True))
