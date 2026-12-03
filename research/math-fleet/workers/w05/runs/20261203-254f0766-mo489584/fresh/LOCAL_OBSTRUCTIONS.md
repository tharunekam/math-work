# Local consequences and limits of two approaches

These paper arguments do not prove the infinite theorem.

## First failure near a late coin

Under the binary-prefix and bounded-rank hypotheses, choose a sufficiently late denomination a with no other denomination within B of it on either side; this is possible for every sufficiently late a by the bounded-difference-multiplicity consequence of the gap hypothesis. For 0≤t<B, appending the binary expansion of t to a gives a candidate.

At t=B−1 the candidate has k+1 coins and cannot be optimal. Let t be the first failure. Uniqueness implies f(a+t)≤wt(t), and the new optimum cannot contain a: otherwise deleting it gives an optimum for t, which is binary. By isolation all its coins are <a. Every one is >t. Indeed, if it contained c≤t, delete c; the surviving optimum represents a+(t−c). By minimality of t this optimum contains a, a contradiction. Since a+t is not a coin, the new optimum has at least two members. The protected interval of the independent record argument further yields t≥2^(H−1), where H is the eventual limsup.

If a→∞ along a sequence and t is made constant by thinning, at least two components of these optima diverge after taking a further subsequence. To see this, order all coins in the multisets, choose constant cardinality, and pass to a subsequence along which each coordinate is constant or diverges. With only one diverging coordinate the total sum a+t forces that last coordinate to differ from a by a fixed integer. A nonzero difference occurs only finitely many times and a zero difference makes the tuple include a. Both alternatives contradict the construction.

## A later small gap need not bound the next gap

Take all powers through 32 and the denominations 54 and 59, followed by every integer ≥65. This is an infinite UniqueSSR system satisfying the upper-ratio condition. Every number below 54 has unique optimum in the finite binary prefix; this includes numbers 32…53 with the 32 coin used once. For 54…59 the optimal multisets are 54; 54+1; 54+2; 54+2+1; 54+4; 59. For 60…64 the optimal multisets are 59+1; 59+2; 54+8; 59+4; 32+32. In 57's only three-coin case, the all-binary minimum is four and the only possible large coin is 54; each asserted two-coin case can be checked by subtracting the available denominations. All later optima are singletons. Hence the gap 6 from 59 to 65 exceeds the preceding gap 5 from 54 to 59. This refutes monotonicity of the entire run of gaps, including in actual infinite extensions. It does not refute an upper bound of 22, the size of the original gap from 32 to 54.

## The stabilized-tail-gcd-one obstruction

Use the periodicity proposition of BOUNDED_RANK.md with p=1. There exist centers n_j→∞ such that every integer in [n_j−j,n_j+j] has rank exactly H. Indeed the complementary set has upper Banach density zero, so its complement has arbitrarily long fully occupied intervals arbitrarily far out. Choose one shortest H-tuple M_j for each center.

For every q-subtuple U_j of M_j and every integer t with |t|≤j and sum(U_j)+t≥0, the shortest length of sum(U_j)+t is at least q. Otherwise replacing U_j inside M_j would lower the length at n_j+t below H. Each individual denomination in M_j tends to infinity, since a bounded coordinate on a subsequence would be contradicted by t equal to its negative, replacing it by the empty multiset. Thus every nonempty subtuple has sum tending to infinity.

More strongly, for each fixed t, q and fixed finite threshold T, all sufficiently late optima at sum(U_j)+t have at least q coins greater than T. To prove this, delete their coins ≤T, of total mass m≤hT. The original center displacement becomes t−m, still within [−j,j] when j≥|t|+hT. The signed lower bound just proved forces at least q remaining coins. This conclusion is uniform across all q-subtuples.

The record argument from RECORD_WINDOWS.md consequently applies with q large coins to every such subtuple simultaneously. For 1≤q<H, choose a large j and a threshold T≥B. The eventual upper rank is H, and every sufficiently far interval of length B/2 meets the rank-H set. At the first hit beyond u=sum(U_j), the strict record requires all binary powers ≤ its offset; the just-proved lower bound supplies q additional coins >T. The competing representation U_j+binary(offset) forces the offset to be exactly 2^(H−q)−1, with optimum U_j plus all the corresponding low bits. By deletion,

    R(u+t)=U_j+binary(t)  for  0≤t<2^(H−q).

For q=H at t=0 the assertion is immediate. This supplies large configurations with all their subtuples protected at once. At q=H the interval width is one. The argument gives no information selecting the H divergent coins in R(n_j+1) beyond their total; these can all differ from the coins in R(n_j). For q≥2, alternative q-tuples can have sums a fixed small distance apart even though single denominations cannot. Ruling out such replacements or exploiting the first finite binary defect in them would require another argument.
