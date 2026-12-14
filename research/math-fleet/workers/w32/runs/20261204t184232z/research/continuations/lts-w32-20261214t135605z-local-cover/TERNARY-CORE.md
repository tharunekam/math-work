# Ternary affine masks: actual core incidence, divisor budget, and overlap-weighted pinned palette

Classification: RESEARCH_ONLY. We allow the intersection of the two singleton strips, rather than requiring exclusive tags. For every selected split p, a point has tag 1 if only its first coordinate equals the designated singleton, tag 2 if only its second equals its singleton, tag 3 if both equal their singletons. The neither-tag is forbidden. All offsets may be independently selected. There is a unique CRT simultaneous shift modulo P=∏p sending the designated residue pair to (0,0) at every p; this shift need not lie near the occupied physical disk. The experiments test disks in different translated positions of this periodic mask, not a claim that the offset family is inequivalent under translation.

## Exact local and pair-dependent divisor budget

Write C(a) for the set of primes at which point a has tag 3 and D(a)=∏_{p∈C(a)}p. For any actual mixed pair with squared norm L, p∤L iff the two tags are strictly opposite arms (1,2) or (2,1). If the two tags agree and are arms, p divides L. One core endpoint forces p|L; two force p²|L. Thus if Q(a,b)=∏_{p: same noncore tag}p, then D(a)D(b)Q(a,b)|L exactly as a mandatory divisibility statement (additional p-adic valuations may occur). In particular all core products and same-arm mass count against the physical label-height budget.

If the fractions of each color in tags 1,2,3 are respectively a_{1,p},a_{2,p},c_{A,p} and b_{1,p},b_{2,p},c_{B,p}, the exact nondividing mixed-edge rate is θ_p=a_{1,p}b_{2,p}+a_{2,p}b_{1,p}. A nondividing local conic has exactly one eligible residue, since the pin is an arm and the opposite point must be the opposite arm. A core pin has no nondividing label. Thus the preceding edge-average argument remains valid with W_p=θ_p, even for nonexclusive union strips, by the same valuation/circle proof.

Moreover E≥Σ_p(c_{A,p}+c_{B,p}+a_{1,p}b_{1,p}+a_{2,p}b_{2,p})log p by the mandatory divisibility; E≤log(4R²). This lower bound on E is a necessary arithmetic budget, not a palette lower bound by itself. Increasing core overlap reduces θ_p but increases mandatory valuation mass; neither alone certifies true scalar mergers.

## Overlap-weighted physical packing

Let all points lie in a norm disk R and M=floor((1+2R/√P)^2). Each binary signature chooses one restricted projection at every selected prime. Its physical points are in one affine lattice coset with spacing at least √P: differences are divisible by the chosen ideal above each p, so their nonzero norm is a multiple of P. Packing disjoint open disks of radius √P/2 proves at most M physical points per signature.

A point with c=|C(a)| cores belongs to 2^c binary signatures. Double counting gives the exact capacity constraint
  Σ_{a∈A∪B} 2^{|C(a)|} ≤ 2^k M, k=number of selected primes.
This works for arbitrary ternary masks, including very sparse physical masks.

Fix a pin a and attained L. At every noncore prime of a the norm-divisibility bit determines which projection any target b on this circle must satisfy: opposite arm when p∤L, same projection as a when p|L (the latter permits a core target). At a core prime of a both projection choices are available, subject to b's actual tags. Therefore the union of allowed binary signatures for this fiber has at most 2^{|C(a)|} signatures. A target b is counted in exactly 2^{|C(a)∩C(b)|} of those signatures. Summing their actual occupancy bounds yields
  Σ_{b:Q(a−b)=L} 2^{|C(a)∩C(b)|} ≤ 2^{|C(a)|} M.
Summing over the actual distinct labels at the pin proves
  K ≥ (1/M) Σ_{b∈B} 2^{−|C(a)\C(b)|}.
This weighted result retains the benefit of shared cores; merely counting all core primes of the pin can give a weaker cap. For instance if the mean of |C(a)\C(b)| over all mixed edges is at most T, Jensen for x↦2^(−x) and averaging over pins give K≥N 2^(−T)/M (N=|B|). No independence of prime-core memberships is used. Also if (m+n)≥δ·2^k M, a pin in one color has 2^c≤1/δ by the capacity constraint, yielding K≥δ min(m,n)/M. Thus with fixed δ and M≤C√log N, this excludes the required accuracy-dependent epsilon/H improvement uniformly at m=floor(N/H), for large N, using min(m,n)≥N/(2H). This is a restricted-density or overlap condition, not a universal planar bound.

## Core-independent small-radius consequence

There is an exact identity between mandatory valuation rate and nondividing rate:
  c_A+c_B+a_1 b_1+a_2 b_2 = 1−θ+c_A c_B.
Indeed 1−θ consists of same-arm, one-core and two-core pairs; the two-core pairs contribute one extra mandatory valuation. Put U=Σ_p c_{A,p}c_{B,p} log p and W=Σ_p θ_p log p. Then E≥S−W+U. The fixed-subset average inequality therefore implies
  K/N · (S+log(1+N/K)) ≥ W−E/4 ≥ S+U−5E/4 ≥ S+U−(5/4)log D.
Here D=4R². This eliminates any tag-balance assumption for a small-radius obstruction. If log D≤(4/5−η)S for fixed η>0, and log(1+N)≤C₀ S, then
  K ≥ 5η N/[4(1+C₀)].
The conclusion is uniform in the smaller color and permits arbitrary correlations and core fractions. More generally any root-scale small-palette sequence in this family with log(1+N)=O(S) must have E≥(4/5)(S+U)−o(S). This is an actual mean split-valuation requirement, not a sufficient arithmetic condition or a root theorem. The final matched experiments deliberately have D>P, so the simple 4/5-radius corollary does not apply to them.

Two elementary real-algebra interfaces are separately staged in TernaryCore.lean; not part of the running 1379-declaration aggregate yet.

## Actual radius-matched experiments and controls

We generated affine ternary CRT classes of index P·D_C for exact core set C. A core prime fixes both coordinates modulo p; an arm fixes one. A reduced 2D lattice basis and finite coefficient search give actual candidate points inside the same physical radius as each prior exclusive mask. All prior points were found; completeness of the candidate universe is not claimed. All searches preserve disjoint balanced colors, but may change binary-tag quotas. The first comparison against per-word-quota exclusive masks therefore conflated the benefit of added core points with the benefit of relaxing quotas: 8 of 12 pure union runs improve, and some masks have nonprimitive spectra.

We then ran an identical-seed unrestricted exclusive control and union/core-reward variants (5,000 trials each), and discovered that some unconstrained searches made all distances divisible by a selected prime. Those nonprimitive raw configurations are preserved but not promoted as primitive constructions. The final matched experiment rejects every move making the selected-prime dividing count 0 or n², thus maintaining both activity and a nondividing edge for each selected prime. Global gcd is independently tested rather than assumed from this filter.

All 36 final matched configurations have primitive spectra, both dividing and nondividing edges at every selected prime, and no radius increase. In 6 of 12 cases the pure union variant improves the matched exclusive control; 5 tie and 1 is worse. At least one union/core-reward variant improves in 7 of 12 cases. The strongest relative improvement among these final comparisons is the 64+64 first-pool shifted witness: exclusive control 2158 attained distances, core-reward 1579 (26.83% reduction), with 25 point-prime core incidences. This is a fairer finite comparison than the initial 2715→1401 reduction, which included quota changes and may use a nonprimitive mask. None of these finite data establish the root's asymptotic scale.

The three ternary experiment stages preserve 24+36+36=96 evaluated configurations, including controls and repetitions, with 43,008+64,512+64,512=172,032 complete mixed edges per norm-form replay. All mandatory divisor checks, local tag-rate identities, and complete palette replays passed. The final constrained cases are additionally checked by overlap-audit.js: exact integer packing-floor checks, all binary signatures per actual fiber, weighted occupancy, and palette lower bounds. These tests are not an enumeration of globally optimal masks. No growing weighted-prime-mass sequence, unrestricted root solution, or upstream proof submission.
