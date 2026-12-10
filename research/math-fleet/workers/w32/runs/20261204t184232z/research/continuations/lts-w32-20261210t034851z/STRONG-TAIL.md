# Strong clean-tail injectivity and the obstruction to lifting norm-only collisions

Research only. This is a stronger restricted-family theorem than the diagonal clean-tail completion bound.

## General common-tail collision condition

Partition disjoint chosen split Gaussian primes into an early and a late group with products G0,G1. Work with full additive profiles in each group. Let v0,w0 be two distinct actual early vector sums computed using product G0. Let T be any actual late vector sum computed using G1. The two full mixed vectors are

    V = G1 v0 + G0 T,    W = G1 w0 + G0 T.

Each late profile has an omitted union U of chosen primes, each with multiplicity 1 or 2. For p in U, write g_p for the chosen Gaussian prime. The exact omission property gives T != 0 mod g_p, and G0 is a unit mod g_p. The two vectors have the same nonzero residue G0*T mod g_p because G1 vanishes. If their rational squared norms coincide, then

    V * conjugate(V) = W * conjugate(W).

Reducing in the field Z[i]/(g_p) and cancelling the common nonzero residue yields conjugate(V)=conjugate(W) mod g_p. Since conjugate(G1) is a unit there (all chosen rational primes distinct, p odd and split), this forces conjugate(v0-w0)=0 mod g_p, or conjugate(g_p) | (v0-w0).

This argument is necessary for ANY equal-norm collision in a common late profile, even if the early labels were different. It uses the opposite Gaussian orientation, not just the rational norm. Thus product_{p in U} p divides N(v0-w0), and each such p must have the correct orientation. There are finitely many eligible new primes for a fixed early difference. For a known old collision, the condition is necessary, not sufficient; exact orthogonality of the new sum and early difference is additionally required.

## Strong separation bound for ALL coefficient choices

Let there be b blocks, t early blocks (1<=t<b), and coefficients c_p in Z[i] of Euclidean length <=H with g_p not dividing c_p. Unit choices are absorbed into c_p. Each type uses one chosen slot per block, and every type occurs once. A and -A are disjoint by exact omission signatures. Let P be the maximum early rational prime. For two distinct early profiles, the difference of early vectors, after division by G0, is a sum of at most 4t signed terms c_p/g_p. Put D equal to the product of distinct chosen Gaussian primes in those terms (at most 4t); this difference equals W0/D for a nonzero Gaussian integer W0. Nonzeroness follows by exact profile detection modulo chosen primes: multiplicities 0,1,2 are distinct mod each odd p after multiplication by its nonzero coefficient. Each numerator term has length <= H P^((4t-1)/2), so

    N(W0) <= 16 t^2 H^2 P^(4t-1) = C.

Suppose every late prime is > C. Because the factor G0/D is coprime to conjugates of all late chosen primes, no such conjugate can divide the nonzero early difference. Hence:
1. For any fixed late profile, all early profiles give DISTINCT squared norms, by the common-tail collision condition above (there is at least one omitted late prime).
2. The early vector sums are pairwise distinct modulo the conjugate of each late prime, even after multiplication by G1. Thus for each omitted late prime at most one early profile makes the full norm dirty.
3. A late profile omits at most 2(b-t) primes. At least E-2(b-t) early profiles have all late omissions clean, where E is the exact number of early profiles.
4. All these clean-tail labels are disjoint across distinct late profiles because the nondividing rational-prime fingerprint restricted to the late group recovers the complete late profile. Within a single late profile they are distinct by (1).

Writing E=product_{j<=t} binom(k_j+1,2), T=product_{j>t} binom(k_j+1,2), V=E*T, we obtain

    K >= max(0, E-2(b-t)) T.

In particular, when E>=4(b-t), K>=V/2. This rules out root-scale compression for ALL small-norm Gaussian coefficients in this strongly separated full-product family (provided E is large enough), with no stochastic cleanliness assumption and no radius assumption beyond what the construction itself chooses. The divergent-mass blocks can be chosen this strongly separated: choose early thresholds large enough, then choose later thresholds beyond C, and each finite block of mass >=1 exists. For b growing and k_j>=2, V/n>= (3/2)^b. This theorem does NOT rule out non-Cartesian masks, coefficients exceeding the separation bound, prime overlaps/orientations not of this form, or substantially weaker separation.

## New actual norm-only collision and lift experiments

gaussian-coefficient-search.js/json: 55000 proposals over five multiblock configurations, of which 19972 meet 4X<q. Exact Gaussian coefficients of norm <=5, arbitrary signs, full-product balanced masks. All saved spectra primitive. The n=8 case with blocks (5,13),(17,29),(37,41) has K=26 from V=27 actual vector profiles. One genuine norm-only coincidence:
    (892,-5119), (3967,-3356), squared norm 26999825.
The lower-radius control has K=27, but the winning actual radius is larger (X=8884625 vs 1743625); both satisfy 4X<q=48612265. No equal-actual-radius improvement claimed. Other four searches found no norm-only collisions, despite reductions in radius in some cases. Both ordered endpoint colors are included in each saved complete count.

The early difference of the witness is (-3075,-1763), squared norm 12563794 = 2*37*41^2*101. Of the new primes 101 and 109, only 101 can preserve that coincidence, with chosen g_101=1-10i (opposite to the divisor 1+10i of the difference). The four tested lifts in strong-tail.js/json give K=81 for both small-coefficient 101 orientations and for the subperiod 10009/10037 lift; the old coincidence disappears. The correct orientation with coefficient c=(-1621,7) preserves the collision in the first-slot diagonal late profile only, yielding K=80 from V=81. It requires N(c)=2627690 and exceeds the strict radius cutoff; this is a sharp necessity witness, NOT a subperiod construction improvement. Its equality is an exact perpendicularity computation. The mixed and second-slot diagonal profiles do not preserve it.

Strong-separation tests: 18 masks with (2,2), (3,2,2), (4,2,2,2) blocks, arbitrary small Gaussian coefficients, all ordered mixed labels enumerated. 7104 mixed pairs, 2016 early-difference/conjugate checks, 234 tail profiles, 1998 conditional label comparisons; all 1998 were later-clean and distinct. K=V in all 18. Five meet 4X<q, thirteen exceed it; theorem is independent of radius. Four lifts add 1024 ordered pairs. These tests do not establish universal injectivity outside the theorem hypotheses. Same-worker mathematical review checked the reduction modulo the chosen prime and cancellation of the opposite conjugate, and the numerator bound; not an external reviewer.

Next: rather than making blocks ever more separated with bounded coefficients, seek weak-separation or large-coefficient masks with small radius achieved by cancellation, sparse non-Cartesian profile choices, or a different geometry that does not pay the full profile count. Do not extrapolate the n=8 witness to growing masks without actual mixed-palette evidence. Root remains open, exact fixed-proportion epsilon/H criterion unchanged.
