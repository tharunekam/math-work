# Full periodic reduction for arbitrary repeated sums

Strengthens PERIODIC_GRID.md: quotient sum injectivity is unnecessary. This is an exact reduction of *all common full-period cases* to a quotient problem, with an explicit multiplicative probability factor. The asymptotic Erdős 161(i) endpoint is still open.

## Statement and notation

Keep the old direction-plane template t on W and nonempty internally compatible projections A,B. Let H be any subspace under whose translations both sets are invariant, h=|H|. Identify W/H with a chosen linear complement K. Set I=A/H, J=B/H as subsets of K, and T=I+J, n=|T|. On T let D be the set of unordered distinct quotient sum pairs occurring as edges of the quotient product grid I×J. Thus {s,t}∈D if a pair of quotient grid positions with the same first or second coordinate maps to s,t. Let d=|D|.

Use t restricted to K as the old template for the quotient problem. Denote by P0 the compatibility probability of the quotient split I,J under an independent unbiased graph on K. Denote by PH the probability of the original split A,B under the same graph law on W. Then

    PH = P0 · 2^(-(h²−1)d − n(h−1)(h−2)/2).

In particular PH=0 iff P0=0. The exponent term is integral and nonnegative even for h=1. Equivalently, for nonzero P0 the constraint rank increases by (h²−1)d+n binom(h−1,2), interpreting the latter as 0 for h=1. If the quotient sum map is injective, n=ab and d=b binom(a,2)+a binom(b,2), recovering the previous formula.

## Proof

The invariant primitive lemma in PERIODIC_GRID.md does not use quotient sum injectivity. Choose H-invariant primitives α and β for A and B, with intra-coset profiles P and Q respectively, and character χ=P+Q. Write coordinates as (i,u) for i∈I, u∈H, and (j,v) for j∈J, v∈H.

Suppose a compatible graph has a grid potential p. Simultaneous H-translation preserves every grid edge label; by connectedness, it changes p by a constant character. Comparing horizontal and vertical representations of an edge lying in a single H-coset of sums forces that character to be χ, exactly as in the injective case. Thus

    p((i,u),(j,v)) = R_ij(u+v)+χ(u)

with a Boolean function R_ij on H for every pair of quotient indices. This time distinct (i,j) can have the same sum s=i+j; we must retain the pair indices initially.

For any such pair, the equations for a graph edge inside the sum coset s are

    g((s,w),(s,w')) = R_ij(w)+R_ij(w')+Q(w+w').

All these edges occur for every (i,j) with sum s, since the fibers are full. Therefore for any two pairs with sum s the two functions have identical pair derivatives and differ only by a constant. There is a unique decomposition

    R_ij(w)=R_s(w)+c_ij,   R_s(0)=0.

This also holds for h=1, when every R_s is identically zero. It yields n(h−1) free bits R_s(w) before the scalar quotient equations.

Now consider distinct sum cosets s,t, with δ=s+t nonzero in K. For distinct i,i' the invariant α-edge profile between their cosets is

    α_ii'(z) = α((i,0),(i',z)).

For nonzero z∈H, the triangle ((i,0),(i,z),(i',0)) has plane span(z,i+i'). Its sign is P(z)+α_ii'(0)+α_ii'(z). Consequently the normalized profile α_ii'(z)+α_ii'(0) equals t(span(z,i+i'))+P(z), a function of the quotient direction and z alone. The analogous normalized β-profile equals t(span(z,j+j'))+Q(z). At z=0 both normalized profiles are zero. Define

    F_δ(0)=0,
    F_δ(z)=t(span(z,δ))+Q(z) for z≠0.

The character χ in the horizontal potential difference changes the normalized α-profile precisely into F_δ, because P+χ=Q. The vertical profile is already F_δ. This is the essential consequence of the *same old translation-invariant template* on both layers: normalized profiles automatically agree even when quotient grid edges collide across different rows or columns, or across orientations.

For a horizontal occurrence joining (i,j) to (i',j) with sums s,t, the mixed grid equation is now

    g((s,w),(t,w')) =
       R_s(w)+R_t(w')+F_δ(w+w')+c_ij+c_i'j+α_ii'(0).

For a vertical occurrence the last three scalar terms are c_ij+c_ij'+β_jj'(0). This follows by substituting the potential form into the grid equations; the common H-coordinate of the fixed endpoint cancels. Thus all repeated occurrences of one quotient graph variable are consistent iff their scalar terms coincide. Since the profiles are already common, no additional constraints remain on R_s.

Put G(s,t)=g((s,0),(t,0)). The scalar consistency equations are exactly the quotient mixed-grid equations

    G(i+j,i'+j)=c_ij+c_i'j+α((i,0),(i',0)),
    G(i+j,i+j')=c_ij+c_ij'+β((j,0),(j',0)).

The zero-coordinate primitives are legitimate graph primitives of the restriction of t to I,J in K. So the allowed assignments to the d scalar variables are precisely those counted by P0·2^d.

Conversely choose any such allowed scalar assignment and any solution c to its quotient equations, and choose arbitrary R_s with R_s(0)=0. Prescribe the graph edges inside each sum coset using the earlier intra-coset formula and between each pair in D by

    g((s,w),(t,w')) = R_s(w)+R_t(w')+F_(s+t)(w+w')+G(s,t).

This is independent of c and consistent across all edge occurrences. The potential p=R_(i+j)(u+v)+c_ij+χ(u) witnesses compatibility. Every allowed graph assignment is obtained this way. Distinct choices of the scalar assignment G or the normalized R_s yield distinct graph assignments: G is read at (0,0), and R_s(w) for w≠0 is read from the intra-coset edge (0,w) after subtracting Q(w).

The number of distinct involved graph variables is E=d h²+n binom(h,2), because every quotient edge has all h² lifts and each sum coset contributes its full internal clique. There are exactly (P0·2^d)·2^(n(h−1)) allowed assignments. Divide by 2^E and simplify to obtain the formula. QED.

## Consequences for the research direction

Take H=Stab(A)∩Stab(B), the maximal common translation stabilizer. It is a binary subspace. The quotient projections then have trivial common stabilizer: any common quotient translation would lift to an additional common translation of A,B. Thus there is no remaining hidden case of common full-period repeated sums. The unrestricted problem reduces exactly to aperiodic quotient collisions and nonuniform graph sampling; the old injective formula is recovered when the quotient sum map has no collisions. The theorem cannot itself raise the dimension at the required asymptotic rate.

The common full-period factor can be very small, but it does not create incompatibility where the quotient is compatible. In the injective quotient case the previous rank comparison proves less suppression than for an injective grid at the same actual cardinalities. In the arbitrary quotient case the scalar quotient rank can vanish through genuine obstructions there; it is not legitimate to assume a uniform nonzero probability. The theorem gives exact counts, not a first-moment estimate over all possible compatible parts.

## Independent exact rank test

factor_audit.py compares the full joint GF(2) system with the quotient joint system using independent edge variables and potentials. It generates arbitrary H-invariant primitives with normalized profiles shared by direction (and the required character relation), including scalar quotient instances that are inconsistent. It also deliberately breaks the profile condition in cases with a genuine repeated quotient edge. Results: 360 tests, 322 consistent and 38 inconsistent, 174 with additional quotient collisions, 30 deliberate profile mismatches, 1,455,185 equations. Every predicted consistency and dimension agrees. This tests the algebraic reduction under the exact hypotheses used in the proof, not the unrestricted root. No claim of originality beyond the fleet's prior notes is made before external priority review.

The Lean companion checks the local descent/Boolean identities only. No full formalization of the counting argument or stock root-checker acceptance is claimed.
