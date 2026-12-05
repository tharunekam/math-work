# Factorial moments with both odd cardinalities at most 301

Let W_d(A) be the increasing-factorial subset moment in LeadingMoment.md. For all finite supports S,T of unrestricted nonnegative indices with odd cardinalities at most 301 and |T|≥3, W₁(S) and W₃(T) are different. This includes every adjacent exceptional support in this size range. The unrestricted-cardinality leaderboard problem remains open.

The common least weight M and the exponent difference j between the products must satisfy the preceding leading-term bounds. The canonical modulo-three and two-cardinality exclusions apply as in the earlier ≤101 proof. Of the remaining 14,901 cardinality pairs, 487 allow any cases at all. There are 701 triples of a pair with an allowed (M,j), the largest M being 4096. The dyadic root search examines 196,577 prefixes with maximum exponent 334. Every terminal prefix is eliminated; no compatible equal nonterminal-prefix moments were encountered.

## Normalized reciprocal bounds

For full length n, and positions E already assigned, let
```
P = Σ[k=0..|E|] e_k(2^(-e) : e∈E) / (d+n−1)_{falling k}.
```
This is the normalized lower bound when the unassigned weights tend to infinity. The actual normalized moment contains only positive additional terms. Let M′=2^(last+1). The sum of the remaining reciprocals is at most 2/M′. The coefficient for one omitted position is the same summand at each k divided by d+n−k−1. For every fixed prefix monomial, the ratio of consecutive omitted-degree terms, starting at degree one, is at most 1/(2M′). Indeed e_{j+1}/e_j is at most (r−j)/[(j+1)M′] for r remaining positions, and the next falling-factor divisor is at least r−j. An upper bound for the entire increment is therefore 4/(2M′−1) times the one-position coefficient.

The fast checker stores the first 33 normalized coefficients multiplied by 2^448 and rounds each positive update down. For all prefixes the sum of rounding errors in these scaled units is bounded by 3n·33. To see this, each added exponent e multiplies the existing total error by at most 1+2^(−e) and introduces fewer than 33 units. The product of these multipliers is below exp(1)<3. The omitted reciprocal degrees contribute less than one more scaled unit. On all positive integral exponents the degree k elementary reciprocal sum is at most 4·2^(−k(k+1)/2), as follows by summing over increasing positions and using ∏(1−2^(−i))>1/4. The latter bound follows from the first two factors and the union bound on the remaining factors. For k≥33 the tail times 2^448 is less than one. The rounding allowance includes two extra units. The lower and upper comparisons use integer cross-products, rounding the upper estimate outward.

For the low binary digits, products of 33 distinct weights are divisible by 2^561, so discarding those degrees leaves every one of the low 448 bits exact. When the low difference is zero, the full integer moments are computed. The proof branches at every possible next index dictated by the first differing binary digit. If one support is full, the opposite completion is uniquely forced. No node required the high-exponent exact fallback in this run. The unrestricted-index argument and treatment of the previously resolved singleton cases are in LeadingMoment.md.

The receipt lists columns s, t, M, j, nodes, largest exponent visited, high-exponent fallback count, compatible equal prefixes, and complete collisions. Run the individual scripts with Node. The formulas and receipt are computer-verified. The general leading-factor inequalities have separate Lean kernel receipts.
