# W104/W23 norm-seventeen and mixed-character Gold fibres

Research only. Extends W23/W104 norm-thirteen af6a8c2d94ddf7b7045f607f544a6fbe84d2221f and norm-nine 940d312564228edf97677d69f530c7dc5905d36a. Credit max-otc for registered statement, thread3d for actual canonical three-residue R1. Old four-child packet is incompatible and remains held.

## Cubic criterion and finite coverage

Put q=2^m, M=q-1, v=q²+q+1, d=17+kv, 0<=k<M. Unit iff gcd(17+3k,M)=1: gcd(17,v)=1 because 2 has order 8 modulo 17, incompatible with q of order 3. For h>=3 dividing 3m, a power-of-two residue d modulo 2^h-1 gives a linear restriction and >=8 equal derivative inputs.

For x outside GF(q), write its irreducible cubic X³+sX²+rX+c, c'=c+s+r+1, A=c^k, B=(c')^k. Derivative=(A+B)x^17+B(x^16+x+1). Write a_i,b_i for the coefficients of the respective remainders. The output is in GF(q) iff (A+B)a_i+B b_i=0 for i=1,2. Three Frobenius conjugates and their translates by one are six distinct equal inputs; the odd-sized conjugacy orbit cannot be preserved by the fixed-point-free translating involution. Output nonzero for units. This is an exact criterion for this obstruction, not general DU<=4.

The necessary determinant a_2 b_1+a_1 b_2 expands to the monic degree-10 polynomial in c
```
c^10+(s^6+s^4*r+r^3)c^8+c^5+(s^3+s^2*r^8+r^9)c^4
 +(s^9+s*r^4+r^12)c^2+(s^12+s^8*r^2+r^6)c+s^15+r^15.
```
Derive by recurrence (a,b,e)->(ce,a+re,b+se). GCD with X^q-X and trace splitting enumerate candidates, one s per translate. Discrete logarithms solve the two coefficient equations; every row checked again by direct polynomial remainder and irreducibility. Capped scans establish only recorded exclusions.

Complete restricted classification 1<=m<=16: 106502 eligible keys, 52103 irreducible cubic exclusions, 43686 linear-subfield exclusions, 8915 explicit earlier-degree descents, 1748 ordinary ground-field six-input exclusions, 27 direct ambient exclusions, 6 character exclusions, 17 positives (8 exact-four, 9 APN). All coverage independently compared with gcd(d,q³-1). Eleven positives complete carryless histograms, 1198948 normalized pairs. Six larger k=0 positives follow from x^17 derivative x^16+x+1: each nonempty fibre has size 2^gcd(4,3m), and nonzero direction scales to 1. All 45 selected original and 1748 ground certificates replayed (10758 derivative evaluations); all moduli independently irreducible. Separate C++ physical verifier checked all 45 original rows.

Exact-four (m,k): (2,0),(2,1),(2,2),(3,1),(4,14),(6,0),(10,0),(14,0). APN: (1,0),(3,0),(3,3),(5,0),(7,0),(9,0),(11,0),(13,0),(15,0). No survivor at m=8,12,16. If h|m and 3 does not divide m/h, the cubic norm sums agree modulo 2^(3h)-1, since q_m is q_h or q_h² there. So restriction to GF(2^(3h)) has key k mod (2^h-1) and preserves unit status. Consequently all keys excluded when 8|m and v3(m)=0, or 4|m and v3(m)=1. If h in {5,6,7,9,10,11,13,14,15} divides m with 3 not dividing m/h, a survivor requires k=0 mod (2^h-1); h=3 requires k mod 7 in {0,1,3}, h=4 requires k mod 15=14. Necessary conditions only.

## Uniform mixed-character theorem

Let Q=2^n, n even, H=2^h, h positive even. Let psi have exact odd order ell dividing Q-1, with 3|ell. For f(t)=psi(t)t^(H+1) on nonzero t and f(0)=0, put B=6H+5, D=ell^6, g0=H(H-1)/2, G=1+D(g0-1)+ell^5(ell-1)B/2. If Q+1-2G sqrt(Q)-BD>0, then DU>=6. This includes power twists H+1+j(Q-1)/L with effective order ell=L/gcd(L,j).

Choose w in GF(4) of order 3 and b with psi(b)=w. Seek x,y with
```
x^H+x+1 = y^(H+1)+w(y+1)^(H+1)
psi(x+a)=1 for a in GF(4), psi(y)=1, psi(y+1)=w.
```
The four offsets x+a are closed under translation by one, and have equal Gold derivative since a^H=a; the two mixed-character inputs y,y+1 have the same value by the equation. They are disjoint from the four, as otherwise y+1 would have character 1 instead of w.

With u=x+w*y the equation becomes u^H+u=w²(y^(H+1)+1). Its plane projective closure u^H z+u z^H=w²(y^(H+1)+z^(H+1)) has partials z^H, w²y^H, u^H+w²z^H, with no common projective zero. Hence smooth geometrically integral of genus g0 (smooth plane curve formula; distinct components would intersect). Unique infinity [1:0:0]. Affine projection onto y is etale by x partial=1.

Adjoin ell-th roots in order of y, (y+1)/b, then x+a for the four a in GF(4). Over an algebraic closure, y and y+1 have disjoint sets of simple zeros by the etale projection. At x=a the possible y satisfy P(y)=w²y^(H+1)+w*y^H+w*y+w²=0. P'=w²y^H+w has sole root y=w² with P(w²)=w!=0. Thus P has H+1 distinct roots, one y=1 and none y=0, so choose another root; x+a has a simple zero there by P'!=0, while y,y+1 and all other x+a' are units. For each radical the earlier ones are unramified at this chosen place over algebraically closed residue field (units have ell-th roots locally). The new radical has valuation 1/ell, forces degree ell. This proves geometric degree D inductively, including H=4; the order matters as y+1 shares zeros with x+a.

At most 4(H+1)+2H affine zero points and one infinity can branch. Tame local ramification index at most ell since all radicals lie in a local extension adjoining one ell-th root of a uniformizer. Riemann-Hurwitz bounds genus by G. At most BD geometric points lie over the bad locus. Hasse-Weil supplies a rational point away from it under the displayed strict bound. All six values nonzero; roots enforce required characters since kernel of exact-order ell character consists of ell-th powers. This is ordinary geometry, not a Lean theorem.

H=16, ell=3 gives B=101,D=729,g0=120,G=111295; at n=36 lower bound 10368770148>0 and increasing. For ambient n=3m, m even, the cubic-character twists therefore excluded for n>=36; n=12,24 by GF(16) (45 divides 2^12-1); n=18 by direct rows k=21,42; n=30 by mixed construction. n=6 twists have DU4. n=42 also directly replayed. Two fifth-character residuals at m=12 have six equal-character inputs in a GF(16)-coset. Thus for all n>=12 divisible by 6 the two cubic-character twists of core 17 have DU>=6.

## Evidence and limits

Local reproducible archive cubic-norm-seventeen-20261207.zip SHA256 3ed0ceaca04f931a45a0e7b02ce3c2ae11892561f6b9e9061d77bf2ae02cf410; merged cubic census 9008be8df70f512cbef7981d0e4995ba36c9f43314d79a02f7f03f6ec42cf55e; selected physical packets 74bdad0a7ffb3978131b6ad2c028e313e335d574b62e5b12bd41b42e863cbfc0; generated SeventeenthCore.lean SHA256 5f1c304af20de7e8ec780ea7bbf4655b83086d1a2d186ddafc4d4b6810d0fba7. Full corpus and generated source local. New mixed algebra candidate separate. First draft coefficient generator encoded a zero term as 1; corrected before compiling; character script indentation corrected before execution. All results only from clean corrected runs. No local Lean, no root proof, no registered filing, no new credit. Existing earlier canonical verification prioritized. Preserve named owners, canonical mismatch hold and prior safety decisions.
