import json,math,sys
from itertools import combinations
sys.set_int_max_str_digits(0)

def split_primes(lo,hi,q):
    sieve=bytearray(b'\1')*hi;sieve[:2]=b'\0\0'
    for p in range(2,math.isqrt(hi-1)+1):
        if sieve[p]: sieve[p*p:hi:p]=b'\0'*len(sieve[p*p:hi:p])
    return [p for p in range(lo,hi) if sieve[p] and p%4==1 and q%p]

def root_minus_one(p):
    return next(i for i in range(1,p) if i*i%p==p-1)

def crt(x,m,y,p):
    return x + m*((y-x)*pow(m,-1,p)%p),m*p

def construction(P,r,starts,extra):
    U=4*r+1
    while U%6!=5: U+=1
    V=U+2;q=U*V;a=(3*V*V-U*U)//2;b=(3*V*V+U*U)//2
    h=[0,b,a];phase=[0,1,1];X=[10*2**j for j in range(P)]
    assert math.gcd(a,q)==math.gcd(b,q)==1 and b*b-a*a==3*q*q
    assert q>4*(2*r-2)**2
    def offlabels(j,l):
        return sorted({(j,l,X[j]-X[l]+i-u,h[i]-h[u]+q*t) for i in range(3) for u in range(3) for t in range(1-r,r) if (t+phase[i]-phase[u])%2})
    labels=[z for j in range(1,P) for l in range(j) for z in offlabels(j,l)]
    assert len(labels)==math.comb(P,2)*(7*r-4)
    selected=[];reserved=[];allocated={z:[] for z in labels};mass=0
    for start in starts:
        ps=split_primes(start,2*start,q)[:len(labels)+1+extra]
        assert len(ps)>=len(labels)+1
        reserved.append(ps[0]); selected.append(ps)
        mass+=sum(math.log(p)/p for p in ps)
        for i,p in enumerate(ps[1:]):allocated[labels[i%len(labels)]].append(p)
    C=math.prod(reserved);M=math.prod(p for ps in selected for p in ps)
    def same_patch():
        return {(q*C*(i-u))**2+(C*(h[i]-h[u]+q*(k-l)))**2 for i in range(3) for u in range(3) for k in range(r) for l in range(r) if (k+phase[i]-l-phase[u])%2}
    palette=same_patch();assert len(palette)==7*r//2-3
    H=[0];lifts=[]
    for j in range(1,P):
        z0,mod=0,1
        if j==1:z0,mod=1,C
        active=[z for z in labels if z[0]==j]
        for z in active:
            _,l,dx,dy=z
            for p in allocated[z]:
                z0,mod=crt(z0,mod,(H[l]-C*dy+root_minus_one(p)*q*C*dx)%p,p)
        for lift in range((len(labels)+len(palette)+1)**2+1):
            hj=z0+lift*mod
            s={(q*C*dx)**2+(hj-H[l]+C*dy)**2 for _,l,dx,dy in active}
            if len(s)==len(active) and not s&palette:break
        else:raise AssertionError('generic lift exhausted')
        H.append(hj);lifts.append(lift);palette|=s
    # Complete actual mixed pairs, directly from coordinates.
    A=[];B=[]
    for j in range(P):
        for i in range(3):
            for k in range(r):
                pt=(q*C*(X[j]+i),H[j]+C*h[i]+q*C*k,j,i,k)
                (B if (k+phase[i])%2 else A).append(pt)
    n=3*P*r//2;assert len(A)==len(B)==n and len({pt[:2] for pt in A+B})==2*n
    actual=set();checks=0
    for pt in A:
        for other in B:
            x,y,j,i,k=pt;xx,yy,l,u,t=other
            d=(x-xx)**2+(y-yy)**2;actual.add(d)
            if j==l:ps=reserved
            else:
                if j<l:j,l,i,u,k,t=l,j,u,i,t,k
                z=(j,l,X[j]-X[l]+i-u,h[i]-h[u]+q*(k-t))
                ps=allocated[z][:len(starts)]
                # Allocation cycles within each block, so select a prime per block.
                ps=[next(p for p in allocated[z] if start<=p<2*start) for start in starts]
            assert len(ps)==len(starts) and all(d%p==0 for p in ps);checks+=len(ps)
    assert actual==palette and len(actual)==7*r//2-3+math.comb(P,2)*(7*r-4)
    assert math.gcd(*actual)==1
    allocated_checks=0
    for z,ps in allocated.items():
        j,l,dx,dy=z;d=(q*C*dx)**2+(H[j]-H[l]+C*dy)**2
        assert all(d%p==0 for p in ps);allocated_checks+=len(ps)
    height=max(abs(z) for pt in A+B for z in pt[:2]);ratio=max(0,len(str(M))-len(str(height))-1)
    while height*10**(ratio+1)<M:ratio+=1
    while height*10**ratio>=M:ratio-=1
    fingerprints=[sum(pow(d,k,p) for d in actual)%p for k,p in [(1,1000000007),(2,1000000009),(3,998244353)]]
    return dict(P=P,r=r,starts=starts,extra=extra,n=n,U=U,V=V,q=q,internal=7*r//2-3,K=len(actual),mixed_pairs=n*n,pair_block_checks=checks,allocated_checks=allocated_checks,block_prime_counts=list(map(len,selected)),weighted_mass=mass,ratio_power=ratio,physical_digits=len(str(height)),period_digits=len(str(M)),lifts=lifts,fingerprints=fingerprints,primitive=True)

if __name__=='__main__':
    scopes=[(3,4,[2000,8000,32000],20),(3,6,[3000,12000,48000],30),(4,4,[4000,16000,64000],40),(4,6,[5000,20000,80000],25),(4,8,[8000,32000,128000],50)]
    res=[]
    for scope in scopes:
        row=construction(*scope);res.append(row);print(row,flush=True)
    with open('conic-crt.json','w') as f:json.dump(res,f,indent=2)
