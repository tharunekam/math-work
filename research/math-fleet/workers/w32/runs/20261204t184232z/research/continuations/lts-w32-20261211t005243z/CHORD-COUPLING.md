# Balanced chord coupling with rational-divisor blocks (research only)

Input: generation 125, commit 8599acb30ffb4c6cb775bb2e4bf8f836bb3077b9, RATIONAL-BLOCKS.md and UNIT-QUOTIENT.md. Unlike the earlier independent scalar lists (complete palettes n²), this construction makes exact, deliberately repeated normalized vectors at many pins on distinct nonconjugate axes. No assertion of solving Erdos661.

Let L≥2, R,S products of b disjoint odd split primes each, with 1≤R≤S, every prime >10L. Let T be a new split prime greater than those primes and at least 400 L² b² S/R. Put M=RST, Q=5M. Let C range over all 2^(2b+1) Gaussian products taking one factor of each prime in M. Fix π=2+i (norm 5). For a group C let U=Cπ, V=C conjugate(π), d=U−V=2iC, so N(U)=N(V)=Q, N(d)=4M. Set c=R or S according to the T bit of C. Write r_U,r_V in [0,Q) for the CRT residues of x such that x+i vanishes in the selected split component of U or V at every prime. These residues agree modulo M and differ modulo 5. All satisfy r²+1≡0 mod Q.

There is a unique k0∈{1,2,3,4} with 4Mc k0≡r_U−r_V mod 5; this congruence holds mod Q because both sides are zero mod M. Choose even positive x_V=r_V+Q or r_V+2Q according to parity. Put x_U=x_V+4Mc(k0+5(L−1)), W=4cQ. Define, with 0≤j,k<L and 0≤a<2L,
    A_U(j)=U(x_U+Wj+i), A_V(k)=V(x_V+Wk+i),
    z_C(a)=c(k0+5a)d, B_C(a)=Q z_C(a).
There are m=2^(2b+1) groups and n=2Lm points per color. U and V differ only at 5 and are not conjugate because M has other split primes.

All A are distinct: norm equality gives equality of the positive scalar, then equality of the Gaussian axis, then equality of index. All B distinct: equal norms force equality of positive multiplier of d (all C have norm M), then C equality by cancellation and uniqueness of Gaussian factorization, then equality of a. A points have exactly one nonzero split component at each prime (the opposite of the selected root), whereas all B have both zero because they are rational Q multiples. Thus colors are disjoint. Each z has rational support exactly c among target primes: at p|M the factor C has exactly one zero component; k0+5a is between 1 and 10L−1, hence not divisible by any p|M; at 5, the multiplier and C and 2i are units. The rational quotient divisors vary by the T bit, R versus S.

## Exact local transport, not residue compression

For equal-norm axes U,V, write w_U=x+i−conj(U)z, w_V=y+i−conj(V)z. The squared distance from U(x+i) to Qz is Q N(w_U). If z=t(U−V) with real t, then
    conj(U−V) z=t N(U−V) (real),
so w_U=w_V whenever x−y=t N(U−V). In the construction,
    (x_U+Wj)−(x_V+Wk)=4Mc(k0+5(L−1+j−k)).
Thus every ordered pair (j,k) has EXACT equality of normalized residual vectors at B_C(L−1+j−k), whose index lies in [0,2L−2]. This creates mL² designated pairs of equal-distance mixed edges. All designated pairs are edge-disjoint: fixing the group, A index and B index determines the other A index, and the two A families are disjoint. Therefore the complete attained palette satisfies
    K ≤ n²−mL² = n²−nL/2.
No assumption that the designated labels are distinct is needed for this inequality. Additional coincidences would only lower K. In the six experiments every one of these mL² labels is distinct and occurs exactly twice; every other label occurs once, so the upper bound is attained exactly for the tested parameters, NOT claimed as a universal formula. The control shifts the U scalars by 2Q, retaining the CRT orientation, even parity, step and B set. No designated equality survives in the tested controls.

## Normalized integer distances, primitivity and physical radius

For any A=H(x+i), B=Qz, N(A−B)/Q=N(x+i−conj(H)z) is a positive integer. All scalars x are even, all z have even coordinates, so these normalized labels are odd. For three consecutive points on one axis when L≥3, the second difference of normalized labels at a fixed B is 2W². Hence the gcd divides 2W²; the only possible prime factors are 2 and primes of Q. For every p|Q choose a B with c not divisible by p (both scale types present), then z has a nonzero split component at p. Choose an A axis whose selected root is that component; the split formula of UNIT-QUOTIENT.md gives nonzero normalized residue. Thus gcd=1 for L≥3. The L=2 cases are certified by exact gcd computation only; no general primitivity theorem for L=2 is asserted. Scaling all coordinates by 1/sqrt(Q) gives the primitive integer squared-distance spectrum, not necessarily integral coordinates.

For the A coordinates (including the shifted control), x_V<3Q, all x< (5+8cL)Q, hence |A|≤(6+8cL)Q^(3/2)≤11cL Q^(3/2). For B, t<10cL, |d|=2sqrt(M), so |B|<20cL Q sqrt(M). Our T bound gives sqrt(M)≥20 b L S, so both A and B radii divided by Q² are at most 1/b (in fact strictly smaller). This is a raw physical bound relative to Q², not Q.

Take the two interleaved prime products of generation 125, with fixed L≥3, all primes above 10L and increasing separated intervals; both weighted masses ∑log(p)/p diverge along the construction by the same PNT-AP argument. Select T as above; Q includes the fixed special prime 5. Thus unbounded block masses, rational divisor count b at every B and raw radius/Q²→0 coexist with actual nonconjugate-axis norm reuse. The palette bound is still quadratic and does not certify even an arbitrarily small fixed constant at the root scale.

## Matching limit of normalized vector equality

For arbitrary distinct equal-norm axes H=a+ib, a fixed nonzero z=u+iv, and scalar lists on each axis at common height 1, consider the actual vector w=x+i−conj(H)z. Its imaginary part determines a v−b u. The circle a²+b²=Q intersects the corresponding affine line in at most two points; for each axis the real part of w determines x uniquely. Thus each actual vector is attained by at most two A points at this B. Algebraically, the identity
    (a u+b v)²+(a v−b u)²=(a²+b²)(u²+v²)
shows that the first projection has at most two possible signed values given the second, and the two projections recover a,b since u²+v²>0. In particular, equal-vector axis collisions at a fixed pin form a matching of axes; one cannot transport a single normalized vector to a growing number of axes by repeating the chord construction. The same statement holds for any fixed common height.

For each pinned norm value D let R_B(D) be the number of distinct Gaussian residual orbits under multiplication by ±1,±i and conjugation actually attained at that B, not the count of abstract representations of D. Every such orbit has at most 8 vectors; each vector occurs at most twice, hence
    |A| ≤ 16 ∑_{D in pinned palette} R_B(D).
If every label is represented by only one orbit at one nonzero B then K≥n/16; more generally a successful balanced little-o family within this common-height equal-axis-norm model must have mean *attained* orbit count per pinned label ≫ sqrt(log n) at every nonzero B, in the sense that the ratio tends to infinity. This does not bound the number of representations of the norm in general; it is a necessary condition on actual vectors, not an upper-envelope count. It points toward nonassociate norm transport, rather than more exact-vector coupling.

## Verification and review

chord-coupling.js uses raw Gaussian coordinates and all mixed squared distances. chord-replay.js reconstructs CRT scalars via a separate CRT summation and Fermat inverses, then independently calculates normalized residual norms, their multiplicity histograms and designated vector equalities. Six cases each with control: n=32,48,128,192,512,768. Each control has n² distinct labels at exactly the same measured maximum radius; each constructed palette is n²−nL/2. Both implementations computed 1,817,088 complete mixed edges each, 2,184 designated exact-vector equalities and 12,480 quotient support checks. Every normalized spectrum was primitive and every radius below Q²/b. The first exploratory trial used p=29 with L=3, violating p>10L; it was rejected before counting and replaced by 37,41. No exhaustive optimization or asymptotic improvement claim.

Ordinary proof review by the same worker: verify sign of conjugate chord difference, congruence mod M and 5, positive scalars, disjoint witness edges, and L≥3 second-difference prerequisite. The separate replay confirms the full attained palette, not merely necessary conditions. No external independent reviewer. Elementary algebraic interfaces in ChordCoupling.lean are separate from the full ordinary argument and the root. No official checker or publication until the exact root is solved.
