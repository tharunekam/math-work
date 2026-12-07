# Exact distance between two singleton diagonal phases

Let Φ(α) be the two sampled characteristic rows of the singleton in DiagonalReturn.lean, extended continuously from natural phases α to the dyadic integers. The row-pair indices start at zero. At index i the pair samples front sites 2i−1 and 2i at time α+i. Front site −1 is always white. Write e_r for the first front site where the singleton rows at times zero and 2^r differ.

For any two distinct phases α,β, let r be the exponent of two in α−β. Their first differing pair occurs at exactly ceil(e_r/2). At every preceding pair both coordinates agree. This remains valid when both records on consecutive ranks happen to lie in the same pair.

Indeed every site j<e_r is invariant under the phase shift 2^r, and hence under any integer or dyadic multiple of it. The bit at j=e_r complements under 2^r and repeats under 2^(r+1), so it complements for every odd multiple. The common sampling delay i does not affect either conclusion. Continuity supplies the statement at all dyadic phases. The candidate pinned Lean module `pending/ProfileDistance.lean` asserts the finite natural-phase version for an arbitrary positive shift p and multiple p+q(2p), using the actual singleton RuleLaw and seed.

Set r(K)=#{r:e_r≤2K}. A specified realized prefix through pair K is equivalent to one residue class of α modulo 2^r(K). Every such prefix has Haar mass 2^(−r(K)); the collection of distinct prefixes has size exactly 2^r(K). For the metric in which a first difference at pair i has distance 2^(−i), the entire orbit therefore has upper box dimension limsup_K r(K)/K and Hausdorff dimension liminf_K r(K)/K. For the Hausdorff upper bound cover by all prefixes along a subsequence attaining the lower limit. For the lower bound the homogeneous prefix masses give the mass distribution estimate at every sufficiently fine dyadic radius. A subset carrying positive Haar orbit mass has both dimensions unchanged, by restricting the same homogeneous measure to it and by counting the minimum number of prefixes needed to carry that fixed positive mass.

Written in terms of the record speeds the two dimensions are respectively

`upper box dimension = 2 / liminf_r(e_r/r)`,

`Hausdorff dimension = 2 / limsup_r(e_r/r)`.

Here the ratio is taken for r≥1 and 2/∞=0. To check the lower limit, consider the last K before the next record enters as well as the first K at which a record enters; rounding changes these ratios by o(1). The formulas describe the embedding determined by actual singleton records, without assigning either unknown asymptotic speed a numerical value.
