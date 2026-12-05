# Off-difference shift rows cannot recur in short pair-sum windows

Let A be an integer B₃ set, S=A+A, and P_t={z∈ℤ:z,z+t∈S}. For nonzero h=a−b∈A−A the h-domino bases are exactly b+A. Consequently:

* If h=a−b and t=d−c are nonzero true vertex differences, there is exactly one base z with z,z+h,z+t,z+h+t∈S, namely z=b+c. In particular the unique three-site progression with true step h is 2b,a+b,2a.
* If just one of h,t is a nonzero vertex difference and the other is outside A−A, there is no such parallelogram. No three-dimensional additive cube in S with three nonzero side shifts can have any true vertex-difference side.
* For t∉A−A, addition P_t×A→ℤ is injective. If an integer interval has H sites and C is any nonempty finite subset of A, then it contains at most (H+diam C)/|C| elements of P_t, uniformly over the interval's location and the off-difference shift.

The first identity follows by B₃ cancellation in an h-domino, as formalized by `on_difference_readout` in [PairSumShiftGap.lean](PairSumShiftGap.lean). A parallelogram with true h consists of two such bases in b+A. Their displacement is therefore in A−A. For a prescribed nonzero t=d−c, uniqueness of the directed difference in A forces the bases b+c,b+d. A nonzero displacement between two parallelograms with the same true h,t is impossible, proving the cube claim. Finally if z+x=w+y with z,w∈P_t and x,y∈A, then any z≠w would give a prohibited parallelogram with sides w−z=x−y and t. This proves injectivity. Adding C to the P_t sites in one interval then uses |C| distinct positions per base inside an interval of H+diam C sites.

For fixed nonzero t in an infinite A, there is always a positive k with kt∈A−A, since a residue class modulo |t| contains two members of A. An off-difference t therefore cannot give k+2 consecutive pair sites spaced by t anywhere in S: these would include a parallelogram with sides t and kt. For a true t the unique three-site progression already prohibits a four-site run.

## Nested prefixes and moving integer shifts

Write A_n for the first n elements of any infinite increasing B₃ sequence. Let t_n be any shifts outside A_n−A_n, and let P_n be their active pair bases in A_n+A_n. The t_n can vary and need not avoid differences involving later vertices. For any family of j_n integer intervals with total length H_n (counted in sites),

    |P_n ∩ union of the intervals| ≤ (H_n+j_n diam C)/|C|

for each fixed finite C⊂A and all sufficiently large n. This follows by applying the finite inequality at A_n. In particular if H_n=O(n) and j_n=o(n), the covered count is o(n): first take the upper limit for fixed C and then let |C| grow. This excludes concentration of a positive fraction in even a growing sublinear number of short intervals. No density hypothesis on A is necessary for this conclusion.

A cubic enumeration hypothesis gives a stronger quantitative test on each individual finite prefix. Suppose f(m)≤Km³ for all m≤n and A_n contains r distinct active bases in an interval of H sites. Using the first m vertices as C yields

    H ≥ rm−Km³                      (1≤m≤n).

Since r≤n for off-difference records, for large r we may take the integer nearest √(r/(3K)). For fixed K this gives

    H ≥ 2r^(3/2)/(3√(3K)) − O_K(√r+1).

Thus a single window containing a positive fraction of n active bases must have length Ω_K(n^(3/2)) under the bounded cubic prefix hypothesis. The elementary unoptimized inequality remains applicable at every finite size.

## Subblocks need not be nested, or include any old points

For B⊂A, at every displacement actually witnessed by a B-pair record the true/off-difference classification in B agrees with that in A. Equivalently,

    (2B−2B) ∩ (A−A) = B−B

for nonempty B. Indeed a true difference in A makes the two pair representations share a vertex and leaves its directed difference between the other two vertices. If both pairs came from B, the resulting endpoints belong to B. This permanence, the true rectangle formula, cube obstruction, direct sum and the integer window inequality are all verified in [PairSumRectangles.lean](PairSumRectangles.lean), with [pinned checker receipt](PairSumRectangles.receipt.md).

It follows that the short-window conclusions apply to arbitrary increasing-cardinality finite samples B_j⊂A, even if they are disjoint and placed arbitrarily far apart. One may take C from anywhere in the infinite A. If αm active sites of a sample of size m lie in a window of at most C₀m sites, every C with α|C|>C₀ gives the explicit cutoff m≤diam C/(α|C|−C₀). The qualitative vanishing also follows from the earlier upper Banach density zero of the full A+A in [FullPairWindows.md](FullPairWindows.md). The direct-sum identity gives the improved finite packing constant one.

## Which cubic finite examples this excludes

In [CriticalPaleyShiftProfile.md](CriticalPaleyShiftProfile.md) and [CriticalFixedShiftCells.md](CriticalFixedShiftCells.md), the records at the specified small integer shifts come from antipodal pair cells. Each cell's exact pair sum is the common high-digit value plus one of p consecutive least-coordinate values. For each claimed fixed accuracy and shift window, n is bounded below by a positive constant times p, and a positive fraction of n active pair sites occur in this single O(n)-length interval. Translating the entire finite set or reflecting it preserves this concentration. Hence such a concentration profile cannot recur at arbitrarily large prefixes of one infinite B₃ sequence, even if every prefix is allowed its own prime, translation, reflection and off-difference shift. The uniform quantitative estimate also excludes it from all sufficiently large bounded-cubic prefix trees at any fixed K and concentration constants.

## A whole class of moment-curve digit systems

The same exclusion applies to arbitrary bounded-width representatives in a digit orientation, without choosing any particular Paley lift. Start with T(x)=(x,x²,x³), apply any invertible affine field-coordinate change, and encode the three coordinate representatives in radix R. Suppose each digit has width at most D≤C₀p. Write γ for the original moment-space direction corresponding to a unit increment in the least digit. Assume the first (linear power-sum) coordinate of γ is zero. For any nonzero ordinary shift |t|<R−2D, the higher raw digit differences must vanish for a pair record, provided R>4D: the low digit difference in [−2D,2D] must be t, and the remaining two raw differences of magnitude ≤2D must vanish successively. The field shift is δ=tγ. If δ=0, field B₂ injectivity makes an ordinary nonzero record impossible. Otherwise write δ=(0,b,c). For b=0 there are no records; for b≠0 the second and third moment equations force the common parameter sum σ=2c/(3b).

Every upper field pair site is therefore

    (σ, (σ²+d²)/2, (σ³+3σd²)/4)

for some d. These sites lie on one affine line parallel to δ, since 3σ/2=c/b. After the digit-coordinate change, their two higher field coordinates are constant. Each higher *raw integer pair digit* ranges over an interval of width ≤2D and one residue class modulo p, so it has at most ⌊2D/p⌋+1 choices. Grouping by both upper raw digits confines all active bases to at most (⌊2D/p⌋+1)² intervals of at most 2D+1 sites (translation by the lag just switches upper and lower bases). The constants depend only on C₀.

It follows that if infinitely many n-prefixes of a single B₃ set admit these quadratic/cubic-plane least-digit realizations with n≥c₀p, then the off-difference active counts are o(n) uniformly throughout the stated small-shift range along those prefixes. The field changes, bases, shifts and placements can all vary. Under a fixed cubic enumeration bound, the count in this regime is O(p^(2/3)) even when n/p is not bounded below, provided the preceding active-window optimization is applied with r≤n. This test uses the finite-field moment identities in [MomentCurveShiftSpectrum.md](MomentCurveShiftSpectrum.md).

There is also a concentration test for the *sample parameters themselves*, independent of any observed lag count. When γ=(0,b,c) with b≠0, let σ=2c/(3b). Among a retained parameter set X⊂Fₚ, at least |X|−p/2 complementary unordered pairs {u,σ−u} are present, by pairing the p parameters under this involution (including its single fixed point). Their sums lie on the affine line just computed, hence in O(1) least-digit windows of O(p) length. The pairs have pairwise disjoint supports, so their sites plus any C⊂A form a direct sum: a difference of two such sites in A−A would force a shared vertex by the true-domino formula. Thus as p→∞ with fixed D/p bound, any sequence of such arbitrary finite samples in one infinite A satisfies |X|≤p/2+o(p). With cubic enumeration, |X|≤p/2+O(p^(2/3)). This occupancy bound requires b≠0; a pure cubic least coordinate has no off-difference small-shift records by the separate moment calculation.

For complete prefixes, an additional elementary condition already prevents trying to place three fixed old distinct vertices directly inside one unbounded-radix moment cloud of this kind: their bounded integer separations eventually force identical higher digits, whereas a moment curve contains no three collinear parameters. The packing and occupancy arguments also apply when all the sampled cloud vertices are remote and the old vertices lie outside the cloud.

The finite test [verify_pair_sum_rectangles.js](verify_pair_sum_rectangles.js) checks 1,249,176 displacement pairs and 2,740,416 interval bounds across 2,039 B₃ sets.

This obstruction distinguishes the location of the pair-sum records. It permits a linear count dispersed through a wider range, including the dispersed constructions in [BoseUnitIntegerLifts.md](BoseUnitIntegerLifts.md) and [InfiniteOrdinaryRainbowShift.md](InfiniteOrdinaryRainbowShift.md). The unrestricted possibility of a cubic infinite enumeration remains unresolved.
