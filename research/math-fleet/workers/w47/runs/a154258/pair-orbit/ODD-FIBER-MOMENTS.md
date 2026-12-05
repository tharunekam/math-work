# Odd-order product-fiber moment obstruction

Pinned observed W47 tip: 8ff41dc474b566dd4beb0c2f0e03e8baa6dd0b68. This is a mathematical sharpening of the unbounded period-incidence inequality, not a root proof, and not a pointwise primality result. It complements the previously checked square collision classification.

## Lemma

Let p be odd, T the least Fibonacci state period modulo p, d>1 an odd divisor of T, and b=T/d. For any index residues r,s modulo b and any c modulo p, the number of pairs (i,j) modulo d satisfying

    F_(r+bi) + F_(s+bj)^2 = c (mod p)

is at most 2d-2. If either coordinate map is injective, the sharper bound d holds. No parity assumptions on c are needed; restricting the pairs to the admissible parity pattern only decreases the count.

Proof. The state A^n(0,1) is distinct over one period, where A(x,y)=(y,x+y). Since b is even (det(A)=-1 forces T even), all states in each fiber have fixed index parity. The identity (2F_(n+1)-F_n)^2 - 5F_n^2 = 4(-1)^n shows a prescribed first coordinate has at most two states. For a prescribed squared first coordinate, the possible states fall into at most two opposite-state pairs: when the square is nonzero they are (x,y),(-x,-y) and, if the quadratic admits a second solution, the analogous second pair; for square zero the bound two is immediate. An odd-order state orbit cannot contain both v and -v, since A^b has period d on its states, and A^(bk)v=-v would imply A^(2bk)v=v, hence d|2k, hence d|k, contradicting p odd. Thus both coordinate multiplicities are at most two.

Write X,Y for the multisets of d values of the linear and squared coordinates. If either is injective there are at most d hits. Otherwise there are at most (d-1)/2 doubled X values, whereas Y has at least (d+1)/2 distinct values. Thus at least one j has at most one matching i, giving <=2d-1 hits. Equality requires every j except a single j to hit a doubled X value; these d-1 occurrences must occupy all (d-1)/2 doubled X values, each twice in Y after translating by c and negating. The exceptional j must hit the unique remaining singleton of X. Consequently X and c-Y agree as multisets.

For p>=7 work in the splitting field of z^2-z-1. Let alpha,beta be its distinct nonzero roots; beta=-alpha^(-1), and delta=alpha-beta has delta^2=5. Binet's formula gives
    F_n = (alpha^n - epsilon*alpha^(-n))/delta,
    epsilon=(-1)^n.
In each fixed-parity fiber alpha^b has exact order d: the two eigenvalues of A^b are reciprocal, so its order equals that of alpha^b; the state orbit has exact period d, and (0,1) has nonzero components on both distinct eigenlines. In particular p does not divide d. The averages of alpha^(kn) over each fiber vanish for k=+/-1,+/-2,+/-4, since odd d>=3 divides none of these k. Hence
    E[X] = 0,
    Var[X] = -2 epsilon_r/5,
    E[Y] = -2 epsilon_s/5,
    Var[Y] = 2/25.
Here Var denotes the algebraic centered second moment in the splitting field; no order or positivity is used. Indeed Y-E[Y]=(alpha^(2n)+alpha^(-2n))/5. If X and c-Y agree as multisets, their centered second moments agree, forcing -5 epsilon_r=1. For epsilon_r=+1 this means p|6, and for epsilon_r=-1 it means p|4. Both contradict p>=7. Therefore 2d-1 cannot occur.

For p=3 the state period is 8, so there is no odd d>1. For p=5 the state period is 20 and the only odd d>1 is 5; the five values F_(r+4i) for every r=0,1,2,3 are all distinct (direct recurrence modulo 5). This gives <=d<=2d-2. QED.

## Minimal-cover consequence

Let P be an inclusion-minimal set of odd primes with assigned residues covering all admissible index pairs for a fixed input parity. For a prime q and j>v_q(6), let G={p in P:v_q(T_p)>=j}; assume it is nonempty and q odd. Set L=lcm(6,T_p:p in P), L0=L/q^(v_q(L)-j+1). There is a pair not covered by P\G, by minimality. Fix its residues modulo L0 in both coordinates, and vary the two upper q-adic coordinates independently modulo L. This preserves the required index residues mod 3 and 2 and noncoverage by P\G. Each p in G sees a uniform d_p-by-d_p product fiber, with d_p=q^(v_q(T_p)-j+1); each pair modulo T_p in that fiber has equal multiplicity among the lifts. The union bound and the lemma give the stronger necessary inequality

    sum_(p in G) (2*d_p - 2)/d_p^2 >= 1.

For d>=q>=3 the summand is decreasing in d, so |G| >= ceil(q^2/(2q-2)) = (q+3)/2. In particular every prime q>=5 occurring in any period of a k-prime minimal cover satisfies q<=2k-3, improving q<=2k and the earlier sharing threshold ceil(q/2). The same argument gives at least three periods in any nonempty q=3 group at a level j>=2.

This condition is for *whole* admissible index-pair covers and inclusion-minimal supports only. It cannot be used to rule out arbitrary finite sampled shift covers, nor to certify a larger consecutive interval. The latest AP-sharing computation at budget 28 uses the weaker threshold; a safe further relaxation is to replace Math.ceil(q/2) by (q+3)/2 and remove explicit rows with any period prime q>2*K-3, still allowing unmodeled free slots to carry all needed factors. Do not claim a budget-29 exclusion until both parities and every partition have completed and been independently replayed.

## Exact small-prime audit

A local exhaustive integer-recurrence and convolution audit (Python standard library) ran through p<=499. It checked 149 odd prime-power divisor cases on 90 primes and 669,928 coset pairs (all residues, no parity exclusion). No bound failure; 21 cases attain 2d-2 (all d=3), the other 128 are strict. This is a reproducible check of the lemma, not a proof for all p.

Replay:
```python
from collections import Counter
from math import isqrt

def primes(n):
    return [p for p in range(3,n+1,2) if all(p%d for d in range(3,isqrt(p)+1,2))]

def period(p):
    a,b=0,1; out=[]
    while True:
        out.append(a); a,b=b,(a+b)%p
        if (a,b)==(0,1): return out

def factors(n):
    q=3
    while q*q<=n:
        if n%q==0:
            k=0
            while n%q==0: n//=q; k+=1
            yield q,k
        q+=2
    if n>1: yield n,1

rows=[]
for p in primes(499):
    F=period(p); T=len(F); odd=T
    while odd%2==0: odd//=2
    for q,k in factors(odd):
        for a in range(1,k+1):
            d=q**a; b=T//d
            X=[Counter(F[i] for i in range(r,T,b)) for r in range(b)]
            Y=[Counter(F[i]**2%p for i in range(r,T,b)) for r in range(b)]
            assert all(max(c.values())<=2 for c in X+Y)
            mx=0
            for x in X:
                for y in Y:
                    z=Counter()
                    for u,m in x.items():
                        for v,n in y.items(): z[(u+v)%p]+=m*n
                    m=max(z.values())
                    assert m<=2*d-2
                    if len(x)==d or len(y)==d: assert m<=d
                    mx=max(mx,m)
            rows.append((p,d,b*b,mx))
print(len(rows),len({r[0] for r in rows}),sum(r[2] for r in rows),
      sum(r[3]==2*r[1]-2 for r in rows))
# 149 90 669928 21
```

Lean integration: reuse the checked fixed-parity and square reflection lemmas for multiplicity; the new obligations are equality rigidity of two multisets and the four finite geometric sums in a splitting field. The proof above is not yet kernel-checked. No official proof submission is justified.
