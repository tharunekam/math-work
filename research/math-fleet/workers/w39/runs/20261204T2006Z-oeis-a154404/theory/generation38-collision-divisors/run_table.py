from collision_profile import *
import time
N=100000;T=10**6
phi=list(range(N+1))
for p in range(2,N+1):
    if phi[p]==p:
        for j in range(p,N+1,p):phi[j]-=phi[j]//p
sieve=bytearray(b'\1')*(T+1);sieve[:2]=b'\0\0'
for p in range(2,isqrt(T)+1):
    if sieve[p]:sieve[p*p::p]=b'\0'*((T-p*p)//p+1)
@lru_cache(None)
def primitive(n):return H(n)
@lru_cache(None)
def extracted(n):
    r=primitive(n);small=[]
    for a,b in [(n+1,n)]+([(n//2-1,n)] if n%4==0 else []):
        for p in range(a,T+1,b):
            if sieve[p] and r%p==0:
                small.append(p)
                while r%p==0:r//=p
    return r,small

def bound(n,ws):
    W=sum(w for m,w in ws);a=defaultdict(Q)
    for m,w in ws:
        g=gcd(n,m)
        if g==n or n%4==0 and g==n//2 or n%8==4 and g==n//4:continue
        a[g]+=Q(w,W*phi[n//g])
    odd=max((min(2,phi[n//g])*v for g,v in a.items() if g%2),default=Q(0));even=Q(0)
    for g,v in a.items():
        if g%2:continue
        if n%4:cost=v
        else:
            h=gcd(n,n//2-g);cost=min(2,phi[n//g])*v if g==h else v+a.get(h,0)
        even=max(even,cost)
    return odd+even

def exact(n,p,ws):
    W=sum(w for m,w in ws);d=Counter();u=[j for j in range(n) if gcd(j,n)==1]
    v=[0]*n;a,b=0,1
    for j in range(n):v[j]=a;a,b=b,(a+b)%p
    assert (a,b)==(0,1)
    for m,w in ws:
        for j in u:d[v[m*j%n]]+=w
    return max(Q(0),Q(max((w for r,w in d.items() if r),default=0)-d[0],W*len(u)))

def icbrt(x):
    lo,hi=0,x+1
    while hi-lo>1:
        m=(lo+hi)//2
        if m*m*m<=x:lo=m
        else:hi=m
    return lo

def prove(p,proved={2}):
    if p in proved:return
    if p<=T:assert sieve[p];proved.add(p);return
    fs=factorint(p-1);assert prod(int(q)**e for q,e in fs.items())==p-1
    for q in fs:assert 1<q<p;prove(int(q))
    for a in range(2,p):
        if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//int(q),p)-1,p)==1 for q in fs):break
    else:raise AssertionError(p)
    proved.add(p)

periods=sorted(set(list(range(1,181))+[192,216,240,288,360,270,200,320,432,252,210,198,336,720,264,480,300,234,324,504,540,576,384,224,280,256,312,204,528,196,208,400,228,864,672,408,448,352,272,184,220,560,396,648,276,232]+[182,186,188,190,212,222,236,244,246,248,260,296,304,306,308,328,330,342,348,372,378,420,440,456,468,600]))
@lru_cache(None)
def known():
    result={}
    for n in periods:
        a,b=fib(n);g=gcd(a,b-1);fs=factorint(g);assert prod(int(q)**e for q,e in fs.items())==g
        for q in fs:
            p=int(q);prove(p)
            if p==2 or p in result:continue
            k=n
            for d in factorint(n):
                while k%d==0 and fib(k//int(d))[0]%p==0 and fib(k//int(d))[1]%p==1:k//=int(d)
            assert k%2==0;result[p]=k
    assert len(result)==256
    return result

def load_extra():
    from pathlib import Path
    src=Path(__file__).resolve().parent.parent/'generation37-period-capacity'/'new-factors.json'
    if not src.exists():src=Path(__file__).resolve().parent/'new-factors.json'
    extra=json.load(open(src))
    out={}
    for n,fs in extra.items():
        n=int(n);fs={int(p):e for p,e in fs.items()};assert prod(p**e for p,e in fs.items())==primitive(n)
        for p in fs:prove(p);assert p not in out;out[p]=n
    assert len(out)==169
    return out

def run(ws,limit=1800):
    W=sum(w for m,w in ws);C=Q(0);short=[];long=[];oldlong=[];seen=known()|load_extra();excl=set(seen.values());excl.update(d for n in periods for d in range(182,n+1,2) if n%d==0);excl.update(range(2,181,2))
    for m,w in ws:
        fs=factorint(fib(m)[0]);assert all(p==2 or p in seen for p in fs);C+=Q(w*sum(p!=2 for p in fs),W)
    for p,n in seen.items():
        v=exact(n,p,ws);(short if n<=180 else long).append(v)
    oldlong=long[:];B=sum(Q(2*w,W*icbrt(2*(N//m)**2//9)) for m,w in ws)
    changed=[];total_gcd=0;scanned=0
    for n in range(182,N+1,2):
        if n in excl:continue
        b=bound(n,ws)
        if b<=B:continue
        scanned+=1;r,small=extracted(n)
        for p in small:
            assert p not in seen;seen[p]=n;v=exact(n,p,ws);long.append(v);oldlong.append(v)
        if r<=1:continue
        k=0;v=1;j=0
        while True:
            j+=1;a=j*n+1 if n%4 else (j*n//2-1 if j%2 else j//2*n+1)
            if a<=T:continue
            if v*a>r:break
            v*=a;k+=1
        oldlong.extend([b]*k)
        if n<=limit:
            parts,c=partition(n,ws,r);total_gcd+=c
            assert prod(v for w,v in parts)==r
            values=[]
            for w,v in parts:
                assert w<=b;values.extend([w]*capacity(n,v,T))
            if len(values)<k or any(w<b for w in values):changed.append([n,k,str(b),[[str(w),v.bit_length(),capacity(n,v,T)] for w,v in parts]])
            long.extend(values)
        else:long.extend([b]*capacity(n,r,T))
    def tab(long):
        long=sorted(long+[B]*1000,reverse=True);ss=sorted(short+[Q(0)]*100,reverse=True);rows=[]
        for s in range(100):
            a=C+sum(ss[:s]);k=0
            if a>=3:break
            while a+long[k]<3:a+=long[k];k+=1
            rows.append([s,k,str(a)])
        return rows
    return dict(weights=ws,charge=str(C),infinite=str(B),limit=limit,scanned=scanned,exact_primes=len(seen),gcds=total_gcd,improved_profiles=changed,old_table=tab(oldlong),table=tab(long))
if __name__=='__main__':
    start=time.time();out={}
    for name,ws in [('odd',[(3,9),(6,8),(9,3),(12,4)]),('even',[(1,14),(2,13),(4,10)])]:
        out[name]=run(ws);print(name,out[name]['old_table'][:2],out[name]['table'][:2],len(out[name]['improved_profiles']),time.time()-start,flush=True)
    json.dump(out,open('result.json','w'),indent=2)
