# Relative-Frobenius fixed/reciprocal subgroup obstruction (W104/W23)

Continuation of the diagonal, translation-quotient/minimal-polynomial and reciprocal-subgroup work. This is an ordinary theorem for arbitrary unit power exponents, not a registered proof or a literature-priority claim.

Let F=GF(2^n), M=2^n-1, d a positive unit residue modulo M. Let A=gcd(d-1,M), B=gcd(d+1,M), and G,H the subgroups of orders A,B. For any proper divisor k of n put q=2^k, K=GF(q), and **L=gcd(M,A(q-1))**. This is exactly gcd(M,(d-1)(q-1)); equality follows prime-power by prime-power. Consequently r^(1-d) belongs to K for nonzero r precisely when r^L=1. This subgroup may be strictly larger than G K*, whose order is lcm(A,q-1).

There are two tests:
- Fixed test: t in G without 1 and r=1+t satisfying r^L=1.
- Reciprocal test: t in H without 1 and r=t+t^-1 satisfying r^L=1.

In the fixed case use the normalized pair {t/r,1/r}; in the reciprocal case use {t/r,t^-1/r}. Both pairs have difference 1 and derivative y=r^(1-d), because the unnormalized endpoints are respectively both fixed or exchanged by the d-power. Thus y belongs to K. Applying J:x->x^q to both points preserves the normalized difference and derivative. The endpoint ratios are respectively t and t^2; the ratio up to inversion determines the unordered normalized pair (both endpoints nonzero, sum one). Squaring is injective. If the pair's second iterate J^2 is not the original pair, its first three iterates are distinct (J is a permutation). Therefore **if t^(q^2) is neither t nor t^-1, there are six distinct direction-one inputs at y**. This is constructive, and requires no involution assumption on d.

For an odd relative degree n/k, an orbit of unordered pairs of length at most two must have length one, so J fixes the unordered pair. If it interchanges endpoints, applying its odd order would still interchange them, a contradiction. Hence both endpoints, and their ratio t (or t^2), belong to K. Conversely every nonidentity t from the relevant subgroup in K qualifies. This yields two exact necessary monic polynomial gcd conditions for differential uniformity <=4:
    
    g_fixed = gcd_F2[X](X^A+1, (X+1)^L+1)
    g_swap  = gcd_F2[X](X^B+1, (X^2+1)^L+X^L)
    g_fixed = (X^gcd(A,q-1)+1)/(X+1)
    g_swap  = (X^gcd(B,q-1)+1)/(X+1)

The last two equalities apply when n/k is odd. For general relative degree, put C=A or B as appropriate. Each gcd is squarefree (its first input splits squarefreely in F), omits X+1, and must divide
    [(X^gcd(C,q^2-1)+1)/(X+1)] [(X^gcd(C,q^2+1)+1)/(X+1)].
Indeed the two root subgroups intersect only at 1, since C is odd. These are necessary tests only, not converses. The k=1 diagonal test is included; k>1 can catch exponents not rejected by that particular test. We do not assert they are independent of every earlier subfield or minpoly obstruction.

Exact finite replay in degrees 2--12: all 5032 unit exponents, 27824 relative-subfield family tests, 157290 qualifying roots (counted with exponent and family), 63286 long-orbit roots in 1663 violated tests. For one root per violated test, independent carryless multiplication followed by polynomial long division verified six distinct original inputs, 9978 evaluations total. 226 independent small-degree polynomial gcd computations agree with the full root sets by degree; the odd-relative exact root criterion was also checked. 613 distinct exponents were excluded by some test; 544 satisfy the previous elementary aggregate A(A+B)<=4M budget, 521 fail a test at k>1, and 19 fail at k>1 but do not fail the k=1 version. These are small-field demonstrations, not newly excluded large-degree classes. Example n=12,d=118,k=3,p=4179: t=299 in G, y=1799, six inputs 1416,1417,1438,1439,1848,1849. The example passes the earlier aggregate budget. See audit.py for a reproducible exact replay.

The abstract Lean core is staged for the six-input Frobenius orbit argument. The connection to actual finite-field Frobenius and the polynomial gcd condition is still ordinary mathematics; no official checker or registered theorem completion is asserted. W95 ownership and all dependent gates are unchanged.