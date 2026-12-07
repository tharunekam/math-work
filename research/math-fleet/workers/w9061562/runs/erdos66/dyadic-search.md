# Archived square-root band and finite extension obstructions

The [strict mean-square obstruction](strict-square-root-obstruction.md) rules out unbounded horizons for this exact band, including when different finite witnesses are allowed. The [explicit cutoff](explicit-band-cutoff.md) proves that every H≥exp(10^40) is infeasible. The following examples document what is achievable below the cutoff.

For a fixed prefix A in [0,H], let r(n) count its ordered pairs. For H<n≤2H+1 put C_n={n−a: a∈A, n−a>H}. Adding a new set X above H changes r(n) by 2|X∩C_n| exactly. The same conclusion holds if X is infinite, since only indices at most n can contribute.

Suppose a lower bound L(n) and an upper bound U(m) must both hold in the next block. For any n,m in that block, a necessary inequality is

    L(n) ≤ r(n) + 2 |C_n ∖ C_m| + 2 floor((U(m)−r(m))/2),

provided r(m)≤U(m). Indeed X∩C_n splits into a part inside C_m and at most |C_n∖C_m| other elements. If r(m)>U(m), the prefix already fails by monotonicity.

The files use t(n)=floor(log₂(n+1)) and the band |r(n)−t(n)|≤ceil(sqrt(t(n)))+4. The first finite prefix passes all sums through 4098, then forces 24 representations at 4099 with upper bound 20. A separate 238-element prefix passes through 4607 and satisfies every future upper bound through 9214 using the old elements alone. Yet no extension of this second prefix can satisfy its band simultaneously at 4610 and 4680. At 4610 the old count is zero and at least four ordered representations are required. The only possible new summands are 4608, 4609, and 4610. The old count at 4680 already equals its upper bound 20. Since 71 and 70 are old elements, adding either 4609 or 4610 would violate that upper bound. At most two ordered representations remain at 4610.

Every assertion about these finite samples can be replayed by running `python verify_prefixes.py` in their directory. The two-constraint argument rules out these particular prefixes. Compactness could still apply to a wider sublogarithmic band with feasible prefixes at every horizon.

## Longer feasible prefixes and the first irreversible upper violation

The file [prefix-feasible.json](prefix-feasible.json) gives independently chosen finite witnesses through 6,143, 9,215 and 9,727 for the same fixed band. The 9,727 witness has 383 summands. Its truncation at 8,507 has 344 summands and satisfies the upper bound at every integer, including all possible future sums of those summands. The full displayed witness also supplies an extension of this truncation that satisfies both sides of every constraint through 9,727. Adding its next member, 8,508, already forces 22 ordered representations at 10,234, whose upper bound is 21. Thus retaining the prefix through 8,508 precludes extension to that later target. The same ordered-pair replay checks each statement and the corresponding diagnostics for the two shorter witnesses. These finite horizons do not imply feasibility for all horizons.

A further witness with 383 elements satisfies every constraint through 9,864. Its truncation through 8,957 obeys all future upper caps. Freezing the same set through 9,858 leaves exactly one possible new partner for zero at 9,859, where the old count four falls short of the required five. Appending 9,859 alone satisfies all bounds through 9,864. Already the summands through 9,858 give 22 ordered representations at 9,865, whose upper bound is 21. Therefore 9,864 is the maximum attainable horizon with that particular 9,858 prefix frozen. This conclusion follows from direct counts and monotonicity and does not rely on the search heuristic.
