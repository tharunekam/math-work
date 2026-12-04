"""Invert sparse triangular-output words at X=10^k, allowing free leading plateaus.

The core uses only integer arithmetic for the exact square condition. The right side is
P^2 = H + 8a*10^j X^(2h), where P=3(2i+1), D(T_i)=T_index.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product,combinations
from math import isqrt
import sys, time, json

@lru_cache(maxsize=None)
def transitions(digit_word,units):
    # One branch per feasible signed difference string, reading low to high.
    states=[(units,0)]
    for i,dd in enumerate(reversed(str(digit_word))):
        q=int(dd)
        if not q: continue
        states=[(b,u+(a-b)*10**i) for a,u in states for b in (a-q,a+q) if 0<=b<=9]
    return states

def twice_tri(xs):
    f=Counter(xs)
    for i,a in xs.items():
        for j,b in xs.items():f[i+j]+=a*b
    return {i:a for i,a in f.items() if a}

def power_of_ten(r):
    if r<=0: return None
    v=0
    while r.numerator%10==0: r/=10; v+=1
    while r.denominator%10==0:r*=10; v-=1
    return v if r==1 else None

def digital_difference(n):
    s=str(n)
    return sum(abs(int(a)-int(b))*10**i for i,(a,b) in enumerate(zip(s[::-1],s[-2::-1])))

def triangular(n):
    v=isqrt(8*n+1)
    return v*v==8*n+1

def verify_family(xs,P,j,h,topdigit):
    for k in (10,13,16):
        X=10**k; idx=sum(a*X**i for i,a in xs.items()); y=sum(a*X**i for i,a in enumerate(P))
        if y.denominator!=1 or y.numerator%6!=3: return False
        M=((y.numerator//3)**2-1)//8
        if len(str(M))!=2*h*k+j or int(str(M)[0])!=topdigit or digital_difference(M)!=idx*(idx+1)//2 or not triangular(M):return False
    return True

def inspect(xs, stats, hits):
    index=dict(xs);twice=twice_tri(index); D=max(twice)
    q0=twice.get(0,0)//2
    # Positive chunks of T_index represented by (5*twice[e])/10 at X^e.
    chunks=sorted((e,5*f) for e,f in twice.items() if e)
    if any(q<0 for _,q in chunks):raise ValueError("overlapping borrow chunks outside supported class")
    if any(len(str(q))>=9 for _,q in chunks):raise ValueError("pilot sample k too small")
    H=[0]*(D+1)
    stats['indices']+=1
    def branch(pos,last):
        if pos<len(chunks):
            e,w=chunks[pos]
            for b,u in transitions(w,last):
                H[e]=8*u
                branch(pos+1,b)
            return
        if last==0:return
        stats['sign_patterns']+=1
        qs=H[0]; t=isqrt(qs)
        # Prime-to-10 denominators would remain in P^2 even at the leading coefficient.
        # A modular screen at a prime independent of the chosen decimal scale.
        prime=1009
        if t%prime:
            p=[t%prime];inv=pow(2*t,-1,prime)
            hs=[]
            for h in range(1,D+1):
                p.append(((H[h]-sum(p[i]*p[h-i] for i in range(1,h)))*inv)%prime)
                if 2*h<D:continue
                if not all((sum(p[i]*p[k-i] for i in range(k-h,h+1))-(H[k] if k<=D else 0))%prime==0 for k in range(h+1,2*h)): continue
                hs.append(h)
            if not hs:return
        else:hs=list(range((D+1)//2,D+1))
        stats['passed_modular']+=1
        P=[Fraction(t)]
        for h in range(1,max(hs)+1):
            P.append((H[h]-sum(P[i]*P[h-i] for i in range(1,h)))/(2*P[0]))
            if h not in hs or P[h]==0:continue
            if not all(sum(P[i]*P[k-i] for i in range(k-h,h+1))==(H[k] if k<=D else 0) for k in range(h+1,2*h)):continue
            beta=P[h]**2-(H[2*h] if 2*h<=D else 0)
            j=power_of_ten(beta/(8*last))
            if j is None:continue
            stats['decimal_top']+=1
            if verify_family(index,P,j,h,last):
                hit={'index':index,'H':H[:],'P':list(map(str,P)),'j':j,'h':h,'leading':last}
                if hit not in hits:hits.append(hit)
    for a in range(10):
        for b,u in transitions(q0,a):
            C=9-8*a+80*u
            if C<=0 or isqrt(C)**2!=C: continue
            H[0]=C
            branch(0,b)

def run(style,maxdeg,coeffmax):
    start=time.monotonic();stats=Counter();hits=[]
    for d in range(1,maxdeg+1):
        for a in range(1,coeffmax+1):
            for c in range(0,12):
                if style=='linear':
                    inspect({d:a,0:c},stats,hits)
                else:
                    for e in range(1,d):
                        for b in range(1,coeffmax+1):
                            inspect({d:a,e:b,0:c},stats,hits)
        print("finished degree",d,"sign patterns",stats['sign_patterns'],"hits",len(hits),file=sys.stderr,flush=True)
    print(json.dumps(dict(style=style,maxdeg=maxdeg,coeffmax=coeffmax,stats=dict(stats),hits=hits,elapsed_seconds=time.monotonic()-start),indent=2))
if __name__=='__main__':
    run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
