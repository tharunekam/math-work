# Joint scarcity for any prescribed rows of the nine signed partition series

Let S be any d≥2 of the row weights 1,…,9. At weighted horizon H, prescribe all signs at positions 1 through ⌊H/w⌋ of row w for w in S. Other rows and tails remain free. Among the 2^(Σ⌊H/w⌋) equally likely prescriptions, the fraction admitting an integer-flat completion through H is at most

    exp(−η (log H)²/log log H)

for every fixed η<(d−1)/6, once H is sufficiently large depending on η. In particular every pair of row weights has a null, compact, nowhere-dense projection of infinitely completable pairs in the product space of fair sign rows. The first row need not be prescribed.

There is also an almost-sure exclusion without independence between different rows: for *any joint probability law* under which two distinct prescribed rows each separately have independent fair signs in their positive positions, almost surely there is a finite horizon at which the two rows cannot be completed. For example this applies when the same infinite random sign sequence is used at two weights.

## Two rows cannot both have a typical logarithmic mean at a large horizon

Write F_w(z)=1+Σ ε_{w,j}zʲ, r=exp(−20 log H/H), a=1−r², a_w=1−r^(2w), and M_w=∫log|F_w(rʷeⁱᵗ)| dt/(2π). Jensen's formula gives M_w≥0. Additivity on products, invariance of angular means under t↦wt, and the [deterministic radial bound](README.md) give

    Σ_w M_w ≤ ½ log((27/56+o(1))/a).

The estimate is uniform for every full extension of a prescription viable at H, provided one chooses viable coefficients of the free rows up to H. In particular the measured rows can themselves be continued arbitrarily beyond H. Set L_w=M_w+½ log a_w. If two rows u,v have L_u,L_v≥−1 then their contribution to the sum is at least −2−½ log(a_u a_v). Since a_w/a→w, this exceeds the allowed total for large H. Every viable prescription has at least d−1 rows with L_w<−1 in **every** continuation of its prescribed rows.

## Conditional estimates at successive horizons

Condition on all prescribed signs up through weighted horizon H₀≤H/(1000 log H). For row w the known positive prefix length m=⌊H₀/w⌋ satisfies w(m+1)log r≥−0.021 for all sufficiently large H. At radius ρ=rʷ one has ρ^(−2(m+1))−1<1. Apply the translated Gaussian log-mean estimate in the [conditional first-row proof](conditional-scarcity.md), using a_w=1−ρ². The conditional mean used for comparison is at least −γ/2−0.021. For every κ<1/3 with κ>0, the conditional probability of L_w<−1 is therefore Oκ(a_w^κ)=Oκ(a^κ), uniformly in the known signs.

Under the independent product law, different prescribed rows stay independent conditional on all their earlier prefixes. A union bound over the d choices of a row exempted from L_w<−1 bounds conditional viability by d·Oκ(a^{κ(d−1)}). Iterate at H_{j+1}=⌈2000H_j log H_j⌉. With y_j=log H_j one has Σ_{i≤j} y_i∼y_j²/(2 log y_j); monotonicity of prefix viability handles the intermediate H. Taking κ>2η/(d−1) gives the stated result.

The projection of the infinite solution set is compact because all sign domains are compact and the defining finite coefficient constraints are closed. Its product measure is zero by the bound. Each nonempty open cylinder has positive product measure, so this closed set has empty interior.

For the assertion without independence between rows, condition on no signs and apply the one-row bound to each marginal. Viability at H forces one of the two events L_w<−1, of total probability Oκ(a^κ). As H tends to infinity this tends to zero, so an infinitely completable pair has probability zero even in this dependent coupling. This step does not claim the product-law rate for arbitrary couplings.
