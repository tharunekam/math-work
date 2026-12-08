from math import gcd, prod
from itertools import product
from collections import Counter
import json
W=360360; mods=(8,9,5,7,11,13); primes=(2,3,5,7,11,13)
# Exhaustive degree allocations; 0 is the forced exponent prime ell.
def parts(n,lo=1):
    if n==0: yield ()
    else:
        for i in range(lo,n+1):
            for tail in parts(n-i,i): yield (i,)+tail
def patterns(d,k):
    for hs in product(range(1,d+1),repeat=k):
        if sum(hs)>d: continue
        for h in range(d-sum(hs)+1):
            for free in parts(d-sum(hs)-h): yield h,hs,free
out={}
for q in (3,5):
    for d in range(1,5):
        counts=Counter(); total=0; residues=[]
        for a in range(1,W):
            if gcd(a,W)>1 or (d%2 and a%4!=1): continue
            A=pow(a,d,W)
            if A%q!=1: continue
            ps=tuple(p for p in primes if p!=q and (p==2 or A%p==1))+(0,)
            if len(ps)>d: continue
            ok=False
            def e(h): return 60+(pow(a,h,60)-1)%60
            for h,hs,free in patterns(d,len(ps)):
                eq=1 if h==0 else 60+(2*pow(a,h,60)-1)%60
                for m in mods:
                    val=pow(q,eq,m)
                    for p,hp in zip(ps,hs): val=val*pow(p or a,e(hp),m)%m
                    possible={val}
                    for hf in free: possible={v*pow(b,e(hf),m)%m for v in possible for b in range(1,m) if gcd(b,m)==1}
                    if (2-2*A)%m not in possible: break
                else:
                    counts[str((ps,h,hs,free))]+=1; ok=True
            if ok: total+=1; residues.append(a)
        out[f'q{q}d{d}']={'union':total,'patterns':dict(counts)}
        if q==5 and d==4:
            predicted=[a for a in range(1,W) if a%2==1 and a%9==1 and a%5==1 and a%7 in (2,5) and a%11 in (3,8) and a%13 in (1,5,8,12)]
            assert residues==predicted
            out['q5wheel_residues']=residues
M0=32*45045; Q=(17,19,31); M=M0*prod(Q)
def tau(n):
    ans=1; p=2
    while p*p<=n:
        a=1
        while n%p==0: n//=p; a+=1
        ans*=a; p+=1
    return ans*(2 if n>1 else 1)
counts=Counter(); first=Counter(); passed={}
for t in range(1,720,90):
    dist=[Counter((5*pow(78*a,(t-1)%(p-1),p)+2*pow(a,4,p)-2)%p for a in range(1,p)) for p in Q]
    for c in product(*dist): counts[c]+=prod(dist[i][x] for i,x in enumerate(c))
cut=2*tau(M)-3; bounds=[2*tau(gcd(M0,j)) for j in range(1,cut+1)]
for c,mul in counts.items():
    for j,b in enumerate(bounds,1):
        if b*2**sum(j%p==x for p,x in zip(Q,c))>j+2: first[j]+=mul; break
    else: passed[c]=mul
out['joint']={'modulus':M,'cutoff':cut,'cells':len(counts),'rows':sum(counts.values()),'pass_cells':len(passed),'pass_rows':sum(passed.values()),'first_failure':dict(first),'pass_mod17':sorted({c[0] for c in passed})}
D=45*23*29*37*41*43*47; l=4407103153671661; factors={2:2,3:3,5:1,13:1,23:1,29:1,37:1,41:1,43:1,47:1,307:1}
assert prod(p**e for p,e in factors.items())==l-1
assert all(all(p%j for j in range(2,int(p**0.5)+1)) for p in factors)
assert pow(10,l-1,l)==1 and all(gcd(pow(10,(l-1)//p,l)-1,l)==1 for p in factors)
assert tau(D)==384 and 2*(D+1)**4<2**192
assert all(p**4<=2**((384//(3 if p==3 else 2))//2) for p in (3,5,23,29,37,41,43,47))
assert (l-1)%D==0 and 8*2<=prod(e+1 for p,e in factors.items() if p!=2)
n=(5*pow(78*l,l-1,M)+2*pow(l,4,M)-2)%M
assert n%M0==0 and all(2*tau(gcd(n-j,M))<=j+2 for j in range(1,cut+1))
assert 5*78**16>M*M+cut and l%W in out['q5wheel_residues']
out['seed']={'ell':l,'lucas_base':10,'factors':factors,'D':D,'n_mod_M':n,'cell':[n%p for p in Q],'odd_divisor_count':prod(e+1 for p,e in factors.items() if p!=2)}
print(json.dumps(out,sort_keys=True,indent=2))
