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

## Which cubic finite examples this excludes

In [CriticalPaleyShiftProfile.md](CriticalPaleyShiftProfile.md) and [CriticalFixedShiftCells.md](CriticalFixedShiftCells.md), the records at the specified small integer shifts come from antipodal pair cells. Each cell's exact pair sum is the common high-digit value plus one of p consecutive least-coordinate values. For each claimed fixed accuracy and shift window, n is bounded below by a positive constant times p, and a positive fraction of n active pair sites occur in this single O(n)-length interval. Translating the entire finite set or reflecting it preserves this concentration. Hence such a concentration profile cannot recur at arbitrarily large prefixes of one infinite B₃ sequence, even if every prefix is allowed its own prime, translation, reflection and off-difference shift. The uniform quantitative estimate also excludes it from all sufficiently large bounded-cubic prefix trees at any fixed K and concentration constants.

This obstruction distinguishes the location of the pair-sum records. It permits a linear count dispersed through a wider range, including the dispersed constructions in [BoseUnitIntegerLifts.md](BoseUnitIntegerLifts.md) and [InfiniteOrdinaryRainbowShift.md](InfiniteOrdinaryRainbowShift.md). The unrestricted possibility of a cubic infinite enumeration remains unresolved.
