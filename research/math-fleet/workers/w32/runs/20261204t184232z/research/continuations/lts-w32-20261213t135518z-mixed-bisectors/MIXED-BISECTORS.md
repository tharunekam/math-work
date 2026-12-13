# Mixed center/rectangle two-sided bisector energy
Research only; distinct from generation 163's ternary excursions. Base 2bceb748a8266ffe1c1155ef5218535d59bb81ee. Extend the rectangle-only theorem in lts-w32-20261213t105231z-fiber-energy/FIBER-ENERGY.md.

Let A,B be disjoint n-point subsets of the integer plane in a common disk of radius R, L=2R. Select disjoint sets of odd split prime powers q, one per rational prime. Write U for the product of the primes powers with A a single residue (center), B on its two isotropic arms, excluding all points equal to the center modulo p. V is the reverse product (B center, A noncentral arms). T is the product of rectangle primes with opposite diagonals, nonisotropic same-color tag difference modulo p, and mixed differences primitive isotropic modulo q. At all center primes every mixed difference is primitive isotropic modulo q. Empty products are 1. K is the ACTUAL attained squared-distance count. The hypotheses imply L²>=UVT because every mixed norm is positive and divisible by UVT.

**Theorem.** If Delta=log(U sqrt(V) T/L)>0, then
K >= n/[1+((3/2-1/n) log T+(1/2-1/(2n))log U)/Delta].
Also apply with U,V interchanged. In particular, a fixed positive logarithmic margin relative to log(UVT) forces a linear bound, not merely a finite-field envelope.

Proof: For distinct b,c in B, h=c-b=g u, g positive integral content, u primitive. Let Q be the product of rectangle powers at which b,c have equal tag, and M the number of A pins on their perpendicular bisector. For M>0, 2(a-b) dot u=g N(u). At q|QV, q divides g and hence the dot product; the primitive mixed isotropic vector a-b implies q|N(u), by the standard two-square identity (one coordinate is a unit). Hence |u|>=sqrt(QV). At q|Q the nonzero isotropic u mod p forces all bisector pins to have the same A tag (their difference is perpendicular to u mod p; unequal A tags have unit norm). The actual tag then agrees modulo q. At every q|U the A tag is fixed regardless. Parameterize all integral bisector points as a0+t Ju, t integral, J quarter-turn; primitivity gives uniqueness and forces QU|t for all pins. For the remaining rectangle primes T/Q the normalized parameter s=t/(QU) has at most two residues modulo q, because u has a unit coordinate and QU is invertible modulo q. For M>=2 put C=binom(M,2), F=floor(M²/4). Multiplying nonzero s differences gives
(L/(U Q sqrt(QV)))^C >= (T/Q)^(C-F).
The ratio (C-F)/C>=1/2-1/[2(M-1)]. Taking logs and rearranging,
log L >= log U + 1/2 log V + log Q + 1/2 log T - log(T/Q)/(2(M-1)).
Multiplying by M and relaxing M/(2(M-1))<=1 yields
M log Q <= M(log L-log U-1/2 log V-1/2 log T)+log T.
For M=1, the base parenthesis is >=-1/2 log U by L²>=UVT, and log Q<=log T. Thus the same inequality with additive log T+1/2 log U is valid for ALL M, including M=0.

Let E=sum M (over unordered B pairs); equivalently E=sum_{a,label} binom(m,2). W=sum M log Q. For each rectangle prime at least binom(m,2)/2-m/4 target pairs in any actual fiber share tag. Thus W >= (E/2-n²/4) log T. Upper bound W by summing the preceding pair inequality with additive log T+1/2 log U over all binom(n,2) pairs. Subtraction gives
E Delta <= n² log T/4 + binom(n,2)(log T+1/2 log U).
Cauchy Schwarz over each pin's at most K attained labels gives n³/K<=n²+2E. Substitute and rearrange. All arguments symmetric on swapping colors. No density, uniform quotas or common independent multiquadratic basis required.

Review: when T=1 the tag term is zero; the theorem still uses the fixed center spacing. M=1 handled separately (cannot use the M>=2 interval argument). Prime powers may have different exponents; use primitive modulo p only for the same-tag inference, but actual tag equality gives divisibility modulo q. No asserted result when Delta<=0. A common isotropic line prime can first be removed by common Gaussian ideal translation/division, changing the physical radius by the ideal's norm square root, but not K; do not use raw radius in the normalized bound. This is a restricted ordinary proof and not a solution of the balanced root. Same-worker review, not external review. The full theorem has not been kernel checked.
