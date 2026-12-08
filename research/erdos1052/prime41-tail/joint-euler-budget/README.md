# One Euler-product budget for disjoint repeated-41 sectors

On the repeated-41 branch of Erdős 1052, suppose the half-exponent has three distinct prime divisors. Under the established forest identities and sector-count estimates, the total 41-adic valuation of the binary forest satisfies **D ≥ 2,063,620**, and the binary exponent satisfies **a ≥ 11,055,954**. The preceding individual-window bounds gave 1,613,632 and 8,645,122. The stronger restrictions come from multiplying the ordinary Euler factors of the disjoint forests before bounding them.

## Physical hypotheses

Write a = 2u, set k = ω(u), and select the unanchored sectors associated with the distinct prime divisors r of u. Each sector i has fᵢ ∈ {0,1}, hᵢ = 5^fᵢ, binary valuation Bᵢ, and 41-adic valuation vᵢ. Let N be the number of sectors and N₁ the number with fᵢ = 0. The existing disjointness, component and no-five arguments give

```
N ≥ max(0, 2k−4),    N₁ ≥ max(0, k−4),    D ≥ Σvᵢ,
vᵢ + fᵢ > 0,         41^D < 2^b,          b+2 ≤ a,    a ≡ 2 (mod 4).
```

For a sector at r, let m = (r−1)/2 ≥ 761. Its exact forest identity is

```
Rᵢ = 5^fᵢ 2^(Bᵢ−rᵢ) 41^vᵢ = Cᵢ Eᵢ,
Cᵢ = 1 ± 2^(−m) + 2^(−2m−1),    Eᵢ = ∏_{p in the sector} (p+1)/p.
```

Hence 1−2^(−761) < Rᵢ and Rᵢ ≤ (1+2^(−760))Eᵢ. For K = {3,5,7,13,127,163,1303,3301,3361,8191}, none of the selected forests meets K and the forests are pairwise disjoint. The complete Euler product is 2. Every omitted factor is at least one, so E(K)∏Eᵢ ≤ 2. This is the `Ambient` premise in Lean, written by cross-multiplication. It holds for any subfamily satisfying the same disjointness. The exact rational comparison is

```
2/E(K) = 592059539155265 / 592026882015232,
18129/18128 − 2/E(K) = 1140468563 / 670766457323257856 > 0.
```

Consequently ∏Rᵢ ≤ (18129/18128)(1+2^(−760))^N. The first term occurs once, and the second occurs once per sector. The Lean proof multiplies the per-sector corrected fractions, applies the single ambient bound and cancels the positive product of their denominators.

## Signed rounding and the integer lattice

Use the integers

```
S = 10^30,
L = 357552004618083693165971307522,
H = 321928094887362347870319429489,
W = 79581600311927913573401911.
```

The checked powering cells put S log₂(41/32), S log₂(5/4), and S log₂(18129/18128) strictly between L and L+1, H and H+1, and W and W+1 respectively. The separate upper correction satisfies (1+2^(−760))^S < 2; the lower one satisfies (1−2^(−761))^(−S) < 2. The formal proofs use natural powers and cross-products throughout.

Define the integer xᵢ = 5vᵢ+2fᵢ+Bᵢ−rᵢ and the lower encoded numerator tᵢ = Sxᵢ+Lvᵢ+Hfᵢ. The cell error S log₂ Rᵢ−tᵢ belongs to [0,vᵢ+fᵢ]. On the **individual lower side**, the upper rounding error is required, giving tᵢ > −1−vᵢ−fᵢ. On the **aggregate upper side**, every tᵢ is a lower approximation, giving Σtᵢ ≤ W+1+N. Thus each of the N upper physical corrections costs at most one integer unit. The vᵢ+fᵢ errors have already been paid in obtaining the individual lower constraints.

Set

```
Δ = 1186 S − 3317 L = 681816389768473172949526,
E = 3317 H − 1067 S = 835490741380907885849547615013,
zᵢ = 1186 vᵢ + 3317 xᵢ + 1067 fᵢ.
```

Then S zᵢ = 3317 tᵢ + Δvᵢ − E fᵢ. For fᵢ = 0, vᵢ ≥ 1 gives S zᵢ > (Δ−3317)vᵢ−3317 > 0, hence zᵢ ≥ 1. For fᵢ = 1, vᵢ ≥ 0 gives S zᵢ > (Δ−3317)vᵢ−6634−E > −S, hence zᵢ ≥ 0. These charges hold for arbitrarily large vᵢ. Summing and applying the common cap yields

```
Δ D + 3317(W+1) ≥ (E−3317)N + (S−E)N₁.
```

Both coefficients on the right are positive. Replacing N and N₁ by the lower bounds above yields the closed formula `prime_count_budget`. If a proof only gives the weaker upper bound Σtᵢ ≤ W+1+cN, replace E−3317 by E−3317c. For two sectors and zero compulsory no-five sectors, the largest integer c for which this linear bound still forces D ≥ 2,063,620 is **8,756,334,646,018,569,971**. At that value the threshold at D = 2,063,619 is exceeded by 5,714 integer units; increasing c by one leaves a deficit of 920. The checked physical allowance is c = 1.

## Integer consequences

At k = 3, N ≥ 2. The right side after subtracting 3317(W+1) is at least 1,407,009,314,527,150,882,376,121,081,288, strictly larger than Δ · 2,063,619. The certified lower bound on 41^S and the binary forest ratio give (5S+L)D < bS, hence b ≥ 11,055,952. The gap b+2 ≤ a then gives the claimed result, which already has a ≡ 2 modulo 4.

| k | Guaranteed N | Guaranteed N₁ | Lower bound on D | Lower bound on a |
|---:|---:|---:|---:|---:|
| 3 | 2 | 0 | 2,063,620 | 11,055,954 |
| 4 | 4 | 0 | 4,514,399 | 24,186,130 |
| 5 | 6 | 1 | 7,206,459 | 38,608,982 |
| 6 | 8 | 2 | 9,898,519 | 53,031,834 |
| 7 | 10 | 3 | 12,590,579 | 67,454,686 |
| 8 | 12 | 4 | 15,282,640 | 81,877,542 |

The k = 3 row is the explicit Lean theorem `three_prime_bound`. The other rows evaluate the same general inequality using integer ceiling and the congruence on a. `JointSectorBudget.lean` takes the exact lower and upper sector restrictions, the combined ambient Euler balance and the indicated forest counts as hypotheses. Deriving the full forest construction from the registered statement remains outside this certificate. The uniform H2 upper bound remains open.
