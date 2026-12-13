# Actual cross-tag triple budget with pair-dependent Gaussian divisors

Research only. Unlike the common rational-center class theorem, this needs no fixed target tag or common divisor for the whole mask.

Let z be an integer Gaussian pin and F a set of distinct integer Gaussian targets, all with actual squared distance L>0 from z. For each selected odd split p=pi conjugate(pi) and each unordered triple T={w1,w2,w3} in F, define
    ell_p = v_p(L),
    e_p(T) = max(0, min_{w in T} v_pi(w)-v_pi(z), min_{w in T} v_conjugate(pi)(w)-v_conjugate(pi)(z)).
For z=0 use e=0, and allow valuation infinity for an individual zero target. Each triple has finite minimum since the targets are distinct. Set
    D_T = product over p with e_p(T)>0 of p^(ell_p+3e_p(T)).
Then the integer doubled area Delta(T)=det(w2-w1,w3-w1) is a nonzero multiple of 2D_T.

Proof. Write H_i=z-w_i, N(H_i)=L. If all three w_i have pi-valuation at least c+e where c=v_pi(z) and e>0, then every H_i has pi-valuation c and conjugate-prime valuation ell_p-c. Every H_i-H_j has pi-valuation at least c+e. The exact equal-norm identity H_i(conj(H_i)-conj(H_j))=(H_j-H_i)conj(H_j) therefore gives conjugate-prime valuation at least ell_p-c+e. Hence every actual chord squared length N(w_i-w_j) is divisible by p^(ell_p+2e). The same argument with orientations swapped allows the maximum e. For any three distinct complex H_i of norm L, put u=H2-H1, v=H3-H1. From conj(H_i)=L/H_i one obtains
    conj(u)v-u conj(v) = -L u v (H3-H2)/(H1 H2 H3).
Taking norms proves the exact circumcircle identity
    4 L Delta(T)^2 = N(w2-w1) N(w3-w1) N(w3-w2).
Since p odd, the chord bounds give v_p(Delta(T))>=ell_p+3e. All targets have the same parity of coordinate sum because N(z-w) mod 2 is that parity plus the pin parity. Thus Delta is even. A positive-radius circle intersects a line in at most two points, so Delta nonzero. This proves the claimed divisor. An odd inert p also works with e=max(0,min v_p(w)-v_p(z)), since v_p(L)=2 v_p(z) when e>0 and every chord is divisible by p^(v_p(z)+e). The experiments here use split primes only.

## Two weighted actual collision budgets

Suppose F lies in a disk of radius R; m=|F|>=3. Every absolute determinant is <=4R^2, so every actual triple has D_T<=2R^2. Define B_{p,e,+} to be the subset of F with pi valuation at least v_pi(z)+e and B_{p,e,-} analogously. Let b_+, b_-, b_intersect be their cardinalities. The exact number U_{p,e} of unordered triples with e_p(T)>=e is
    C(b_+,3)+C(b_-,3)-C(b_intersect,3).
Consequently
    sum_p log(p) [ell_p U_{p,1} + 3 sum_{e>=1} U_{p,e}]
        <= C(m,3) log(2R^2).
This is a budget for ACTUAL equal-distance fibers, not an upper-envelope count of congruence possibilities. It permits differing active prime sets for different triples. No common-tag or equal-prime-scale assumption.

A stronger angular budget uses the m cyclically consecutive triples T_j in the actual circle order (with multiplicity at m=3). A strictly convex polygon in the disk has perimeter <=2 pi_constant R and exterior angles summing to 2 pi_constant. For edge lengths l_j, l_(j+1) and turning angle theta_j,
    2 D_{T_j} <= |Delta(T_j)| <= l_j l_(j+1) theta_j.
By Holder,
    sum_j D_{T_j}^(1/3) <= (4 pi_constant^3 R^2)^(1/3),
and by AM-GM,
    sum_j log D_{T_j} <= m log(4 pi_constant^3 R^2/m^3).
If C_{p,e} is the count of cyclic triples with e_p>=e, then the left hand side is exactly sum_p log(p)[ell_p C_{p,1}+3 sum_e C_{p,e}]. An angle-order-independent lower bound is
    C_{p,e} >= max(L_+, L_-, L_+ + L_- - b_intersect),
    L_+ = max(0,3 b_+-2m), L_- = max(0,3 b_--2m).
Indeed each missing point belongs to precisely three cyclic triples, and an all-intersection triple starts in the intersection. In particular if at every p of a block an excess of at least one occurs in the same orientation for at least (2/3+delta)m targets (orientation may vary with p), then
    3 delta sum_p (ell_p+3) log(p) <= log(4 pi_constant^3 R^2/m^3).
These are necessary conditions for a large actual pinned fiber. They do not claim that any admissible tags realize equal lengths. The upper bound remains valid for centers outside the disk. This is distinct from the earlier two-point weighted valuation-clique or fixed-tag rational-center theorem: the divisor is chosen separately for every actual triple, the exponent is ell+3e, and the counting constraint uses exact high-valuation subset intersections.

## Exact tests and review

cross-tag-triples.py imports the two already committed independent coordinate generators, computes every mixed squared distance using the expanded dot-product formula, and checks every actual triple, including different tags. It also creates six new balanced wedge-vs-Gaussian-disk diagnostics with exact valuations (not claimed to be subperiod). The combined run contains 40 configurations and 4387512 mixed edges per Cartesian traversal; 36778 actual triple identities, 75 active prime triple checks, 52 equalities in the full predicted divisor, and 17226 triples spanning multiple tags. The 18 recovered real multiplier masks yield 208 triples, none with active excess. The 16 new complex masks yield 680 triples, eight with active excess. The six disk diagnostics yield 35890 triples including 67 active, with largest actual fiber 9. Example n=196, k=2+i, R=8, K=412, largest fiber 8, 55 active triples and 44 exact sharp divisor equalities. The other disks have much larger complete palettes; no root-scale improvement or optimality claim.

Same worker ordinary review checked both orientations, ties and zero targets, parity, the exact circle identity, the inclusion-exclusion count, and the cyclic union bound. The earlier label-sensitive common-class theorem can also be recovered at a physical level by putting all targets in one common ideal: at a prime with a positive denominator deficit e, the physical determinant contains p^(ell+3e). The new proof bypasses the Gaussian gcd normalization and applies when the common ideal is chosen per triple. The new ordinary theorem is not yet formalized end to end. No official root checker or submission.
