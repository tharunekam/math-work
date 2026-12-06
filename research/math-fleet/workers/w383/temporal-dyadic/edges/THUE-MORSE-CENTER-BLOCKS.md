# Thue–Morse edge phase in actual stationary-center blocks

Let N=2^k≥16, q≥0, and 8≤t≤N−8. Put τ(q)=the binary digit sum of q modulo two. For the genuine singleton Rule 30 orbit let c(a) denote its bit at the stationary origin. Write I_q(t) for the following explicitly defined bit. Put M=qN and for every 0≤d<M let s=t+M−1−d. XOR all products x(s,j)x(s,j+1) with −s+3≤j≤s−4 and [X^(d+j)]P^d=1, where P=1+X+X² over F₂. When q=0 this is the empty XOR.

Then **c(qN+t)=c(t) XOR τ(q) XOR I_q(t)**. In particular every equal-weight Thue–Morse pair of neighboring q-blocks has the usual left/right cone fringes replaced by a known opposite scalar phase, without a statistical hypothesis on the interior. These are actual stationary-center bits at arbitrary multiples of the dyadic scale. The unknown I_q(t) can still correlate with either phase.

## Every eventually periodic edge has a common factor

For M>0 use F_M(X,Y)=Σ_{u=0}^{M−1}Y^u P^(M−1−u). With M=qN,

    F_(qN) = F_N Σ_{a=0}^{q−1} Y^((q−1−a)N) P^(aN).

For a single shell b(s) of dyadic period ρ dividing N, after it settles we may reduce modulo Y^ρ−1. The last factor becomes Q_q(X^N) where Q_q(Z)=Σ_{a=0}^{q−1}(1+Z+Z²)^a. For a shell exponent H=qN+t−e (e=r+1 on the left, r+2 on the right), a coefficient at Z^v uses exponent (q−v)N+t−e of the reduced F_N. Its support in X lies between N−ρ and 2N−2 by the factorization in SCALE-STABLE-SHELLS.md. If t≥ρ+e and t≤N−2ρ, only v=q−1 is possible. Thus this shell contributes C_q times its single-scale finite-torus value, where C_q=[Z^(q−1)]Q_q. At q=0 use C_0=0 directly.

Put A=1+Z+Z². Parity separation of the powers gives Q_(2q)=(Z+Z²)Q_q² and Q_(2q+1)=Q_(2q)+A^(2q). The coefficient [Z^q]A^q is one for all q: reflecting its symmetric coefficients pairs off every other term and its value at Z=1 is one. This yields C_(2q)=C_q and C_(2q+1)=C_q+1, with C_1=1 and C_0=0. Consequently **C_q=τ(q)**. The homogeneous linear contribution in M steps is c(t): P^(qN)=P^q(X^N), and all noncentral displacements in the initial row at t<N are outside the singleton cone.

This argument applies to the expanding strips of the earlier notes as well. For every q with even binary digit sum, and all t outside the same O(N/k²+k) exceptional offsets, every periodically settled shell up to left depth 5k−O(log k) and right depth 2k−O(log k) already contributes zero on its own.

## The first three physical pairs have combined phase one

Write the moving left cells as L_j(s)=x(s,−s+j) and right cells as R_j(s)=x(s,s−j). L_0=R_0=1 at all times, L_1=1 for s≥1, L_2=0 for s≥2. Thus the first three left pair traces, after s=2, are 1,0,0. On the right R_1=R_2=s mod 2, and R_3=floor(s/2) mod 2 by integration of R_1 OR R_2. The three right pair traces are s mod2, s mod2 and [s≡3 mod4]. They are periodic from the start.

Use ρ=4. For residues t=0,1,2,3 modulo 4 the single-scale torus formula of SCALE-STABLE-SHELLS.md returns the same left triple (1,0,0) and right triple (1,0,1). This finite table uses just [1,7,21,107] as the bitmasks of P^0,P^1,P^2,P^3. The total XOR is one. The source is partitioned between these disjoint six shells and the strict interior −s+3≤j≤s−4. Combining the exact homogeneous bit and the shell multiplier proves the displayed identity.

## A discrepancy implication

Pair the physical blocks q=2b and q=2b+1, 0≤b<B. For each nonexceptional t at which I_(2b)(t)=I_(2b+1)(t), the two center bits are opposite, because τ(2b+1)=1+τ(2b). Let M(B,N) count the unequal interior parities on these matched offsets. If S(L) is the signed count (black minus white) among the first L center bits, then

    |S(2BN)| ≤ 2 M(B,N) + 30B.

There are N−15 included offsets and 15 excluded offsets in each block. Thus a sufficient condition for zero stationary mean is liminf_(k→∞) limsup_(B→∞) M(B,2^k)/(B2^k)=0. For fixed N the leftover at an arbitrary cutoff has fewer than 2N positions. This condition is not assumed or established. The weaker exact signed identity says the entire block-pair discrepancy comes from unequal interior parities and the 15 end offsets; changing to signed rather than absolute mismatch counts does not require sparsity.

The adjacent executable directly constructs the physical orbit and the Green rows, independently tests all six shell factors for q=0,...,24, and also checks the stationary center against the raw interior calculation. The written all-scale proof and the finite replay are distinguished from a Lean acceptance.
