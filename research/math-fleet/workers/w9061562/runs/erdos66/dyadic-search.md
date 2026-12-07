# Finite extension and a two-constraint obstruction

For a fixed prefix A in [0,H], let r(n) count its ordered pairs. For H<n≤2H+1 put C_n={n−a: a∈A, n−a>H}. Adding a new set X above H changes r(n) by 2|X∩C_n| exactly. The same conclusion holds if X is infinite, since only indices at most n can contribute.

Suppose a lower bound L(n) and an upper bound U(m) must both hold in the next block. For any n,m in that block, a necessary inequality is

    L(n) ≤ r(n) + 2 |C_n ∖ C_m| + 2 floor((U(m)−r(m))/2),

provided r(m)≤U(m). Indeed X∩C_n splits into a part inside C_m and at most |C_n∖C_m| other elements. If r(m)>U(m), the prefix already fails by monotonicity.

The files use t(n)=floor(log₂(n+1)) and the band |r(n)−t(n)|≤ceil(sqrt(t(n)))+4. The first finite prefix passes all sums through 4098, then forces 24 representations at 4099 with upper bound 20. A separate 238-element prefix passes through 4607 and satisfies every future upper bound through 9214 using the old elements alone. Yet no extension of this second prefix can satisfy its band simultaneously at 4610 and 4680. At 4610 the old count is zero and at least four ordered representations are required. The only possible new summands are 4608, 4609, and 4610. The old count at 4680 already equals its upper bound 20. Since 71 and 70 are old elements, adding either 4609 or 4610 would violate that upper bound. At most two ordered representations remain at 4610.

Every assertion about these finite samples can be replayed by running `python verify_prefixes.py` in their directory. The argument only rules out the displayed prefixes for this particular band. Establishing uniform feasibility at arbitrarily large horizons for one fixed sublogarithmic band would be enough for an infinite witness by compactness. Finite checks alone do not establish that feasibility.
