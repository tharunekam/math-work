# Weighted short-cap sections and a divisible code

Conditional on the regular F_3^7 translation model with (v,k,m)=(2187,3,27); inputs CAP-SECTIONS.md and EXTENSION-112.md. This does not solve the registered theorem or change any owned search ranges.

There are 112 short projective directions S and 109 vector hosts H of dimension three. Each host contains exactly four shorts forming a quadrangle. Each nonshort belongs to exactly one host and two distinct hosts intersect in dimension at most one. For short s put w(s)=(d(s)-1)/3, where d(s) counts containing hosts. Earlier counts give nonnegative integral weights of total 108. The three other shorts in every host through s are distinct across hosts, so 3d(s)<=111 and w(s)<=12.

For a vector subspace U of dimension e, let P=(3^e-1)/2, n=|S intersect PG(U)| and W=sum of section weights. Let a,b,c,d count hosts whose intersections with U have vector dimensions 3,2,1,0. They sum to 109 and vanish outside max(0,e-4)<=r<=min(3,e). Counting all projective incidences yields 13a+4b+c=P+3W. Short incidence count I=n+3W is at most 4a+2b+c: a projective line contains at most two cap points. If y of the b intersections contain two shorts, y>=max(0,I-4a-b-c). Those y pairs and the six pairs per contained host are all different, since a common pair forces a common two-dimensional vector subspace. Hence 6a+y<=binom(n,2). Also W<=12n, n>=4 if a>0, and 13a+b<=[e choose 2]_3 by counting distinct vector 2-spaces in U.

For e<=4, a<=1 (a=0 for e<3). For e=5, annihilators in U* of contained hosts are pairwise disjoint 2-spaces except zero: two contained hosts intersect in exactly one dimension, so their sum is U. Hence a<=floor(242/8)=30. For e=3 a cap has at most four points, since the six secants of any quadrangle cover its nine complementary directions; e=2 has at most two.

## Hyperplanes: at most 17 contained hosts

For e=6, c=d=0, b=109-a, so W=24+3a. Short incidence capacity implies n+7a<=146; pair counting implies binom(n,2)>=12a+n-37. If a>=18, then 4<=n<=20 but n(n-3)/2>=179, impossible (maximum 170). Thus a<=17, W<=75. If a=17 then 20<=n<=27 and at least 65+n crossing hosts meet U in a two-short line. The positive-weight support spans the full seven-dimensional vector space: otherwise some hyperplane would contain all weight 108.

## Exact integer relaxation

The following standard-library Python enumerator was executed successfully, and a separate JavaScript enumeration of these necessary inequalities confirmed the same maxima. It enumerates a,b,c,n and checks whether an integer y satisfying the necessary bounds exists; maxima are not claimed geometrically attainable.

```python
from math import comb
for e in range(1,7):
    P=(3**e-1)//2
    L=(3**e-1)*(3**(e-1)-1)//16
    limit=[0,0,0,1,1,30,17][e]
    cap=[0,1,2,4,40,112,112][e]
    largest=-1
    for a in range(limit+1):
      for b in range(min(109-a,L-13*a)+1):
        for c in range(110-a-b):
          counts=(109-a-b-c,c,b,a)
          if any(counts[r] for r in range(4) if r>e or r<e-4): continue
          W,rem=divmod(13*a+4*b+c-P,3)
          if rem or not largest<=W<=108: continue
          for n in range(max(4*bool(a),(W+11)//12),min(cap,P)+1):
            if 3*W+n>4*a+2*b+c: break
            lo=max(0,3*W+n-4*a-b-c)
            if lo<=min(b,comb(n,2)-6*a): largest=max(largest,W);break
    print(e,largest)
```

Stdout, exit zero:
```
1 12
2 24
3 36
4 39
5 51
6 75
```

## Code consequences

Form a 7 by 108 generator matrix G over F_3 with w(s) copies of a nonzero representative of s as columns. It has rank seven by the hyperplane bound. Any nonzero linear functional yields a word of Hamming weight 108-W, where W is the weight of its kernel hyperplane. Thus every nonzero weight is divisible by three and lies between 33 and 84. The code is self-orthogonal: x dot x equals its Hamming weight modulo three, and polarization yields x dot y=0. Hence G G^T=0. For i independent functionals their common kernel has dimension 7-i; the generalized Hamming weights satisfy d_1>=33, d_2>=57, d_3>=69, d_4>=72, d_5>=84, d_6>=96, d_7=108.

These constraints apply to every cap in the conditional model, not just a Bose embedding or symmetry type. They are necessary, not sufficient. No Lean acceptance or upstream root proof is asserted.
