"""Finite structural checks for the exponential-envelope argument.
Only the primes <= 127 and truncated exp polynomials are tested. No numerical
experiment establishes the asymptotic moment bound or prime distribution.
"""
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from collections import Counter

Y=84
T=5
P=127
M=4
F=[0,1]
for _ in range(Y): F.append(sum(F[-2:]))
C=[comb(2*t,t)//(t+1) for t in range(T+1)]
ps=[q for q in range(3,P+1,2) if all(q%d for d in range(2,isqrt(q)+1))]

def period(q):
    a,b=0,1; vals=[]
    while True:
        assert (b*b-a*b-a*a)%q in (1,q-1)
        vals.append(a)
        a,b=b,(a+b)%q
        if (a,b)==(0,1): break
    assert max(Counter(vals).values())<=4
    return len(vals)

periods={q:period(q) for q in ps}
# Exact partial exp polynomial and its derivative; no float comparisons.
def E(w,m=M):
    return sum((w**j/Q(factorial(j)) for j in range(m+1)),Q(0))
L=Q(1); cap={}
for q in ps:
    L*=Q(q-1,q-2)
    cap[q]=L*E(L,M-1)/Q(q-2)

checks=Counter()
for r in [1,2,4,8,16]:
    protected=[(4*T+4+3*i,1+(2*i)%T) for i in range(r)]
    assert protected[-1][0]<=Y
    H=[F[s]+C[t] for s,t in protected]
    inventory=[(s,t,F[s]+C[t]) for s in range(2,Y+1) for t in range(1,T+1) if (s,t) not in protected]
    assert len(set(H))==r and all(z not in H for _,_,z in inventory)
    allweights=[]
    for h in H:
        weights=[]
        for t in range(1,T+1):
            row=[z for _,tt,z in inventory if tt==t]
            hist=Counter(); sumE=Q(0)
            for z in row:
                w=Q(1); acc=E(w)
                for q in ps:
                    if (h-z)%q==0:
                        hist[q]+=1
                        prev=w; w*=Q(q-1,q-2)
                        delta=E(w)-E(prev)
                        assert 0<=delta<=cap[q]
                        acc+=delta; checks['increments']+=1
                assert acc==E(w)
                sumE+=acc; weights.append((z,t,w));checks['telescopes']+=1
            # Period count <= 4 times the number of whole/partial periods.
            bound=E(Q(1))*len(row)
            for q in ps:
                bound+=4*((Y+periods[q]-1)//periods[q])*cap[q]
                assert hist[q]<=4*((Y+periods[q]-1)//periods[q])
                checks['period_count']+=1
            assert sumE<=bound
            checks['row_moments']+=1
        allweights.append(weights)
    # All weight rows share the same indexed inventory (duplicates retained).
    sums=Q(0); summaxE=Q(0); sumallE=Q(0)
    for col in zip(*allweights):
        assert len(set((z,t) for z,t,_ in col))==1
        vals=[w for _,_,w in col]
        w=max(vals); sums+=w
        v=E(w); u=sum(map(E,vals))
        assert v<=u
        summaxE+=v;sumallE+=u;checks['maxima']+=1
    assert E(sums/len(inventory))*len(inventory)<=summaxE<=sumallE
    checks['jensen']+=1
    print('family',r,'inventory',len(inventory),'mean_max',float(sums/len(inventory)), 'mean_trunc_exp',float(summaxE/len(inventory)))
print('PASS', 'primes',len(ps),'periods',sum(periods.values()),'checks',dict(sorted(checks.items())))
