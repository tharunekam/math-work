# An arbitrary deletion budget for rounded B_h prefix grafts

Retain the setup of [the uniform rounded transplantation theorem](UniformRoundedPrefixTransplant.md), with m old sites through M and a source B_h sequence A of nonnegative integers. Given an arbitrary integer deletion budget B≥0, one may prepend the prescribed prefix to an affine rounded copy r+⌊λT⌋ of a subsequence T of A while deleting at most B source sites. Define

    L_h(m,B)=(m+1)^max(1,2h−4)+(m+1)^(2h−2)/(B+1).

One may choose a positive rational λ≤C_h L_h(m,B) and an integer r with hM+h<r≤hM+C_h L_h(m,B), uniformly in M and in the source. In particular a prescribed finite prefix supports an **entire** rounded affine copy of A at multiplier O_h((m+1)^(2h−2)), with no deletions. For h≥3 at most (m+1)² deletions already suffice to obtain the smaller multiplier O_h((m+1)^(2h−4)).

For h=3 the tradeoff is λ=O(m²+m⁴/(B+1)). At the three levels B=0, m and m² it gives respectively O(m⁴), O(m³), and O(m²). For h=2 the formula is λ=O(m+m²/(B+1)), since the source need only be B₂ and the one-versus-two case is handled entirely by phase avoidance.

## Uniform proof

Let B₁=⌊B/2⌋ and B₂=B−B₁. Choose an integer Q sufficiently large compared with L_h(m,B), with an h-dependent constant. As in the preceding theorem choose λ∈[Q,2Q] rational. Completely avoid every positive old sum discrepancy for equal tail counts t≥2 whenever it lies within t of a positive integer multiple of λ. This costs Lebesgue length O_h((m+1)^(2h−4)) for h≥3 and zero for h=2.

For t=1 let C(λ) count the unordered pairs of distinct old (h−1)-sums whose difference lies within one of a positive multiple of λ. Its integral is O_h((m+1)^(2h−2)) by the elementary bounded-length estimate from the preceding theorem. Stretches with C(λ)>B₁ occupy at most the integral divided by B₁+1, which is O_h((m+1)^(2h−2)/(B+1)). Thus the stretch may also satisfy C(λ)≤B₁. Delete one endpoint for each realized positive source difference as in the uniform proof. This removes at most B₁ sites.

For h≥3, fully avoid every positive unequal count pair (j,k) other than (1,2) when choosing the integer offset among Q consecutive integers above hM+h. This costs O_h((m+1)^(2h−4)) offsets. For any particular one-versus-two old choice U∈(h−1)P, V∈(h−2)P, at most O_h(1) offsets have

    dist(r−(U−V), λℤ)≤2.

Consequently the sum, over all Q integer offsets, of the number of dangerous one-versus-two old choices is O_h((m+1)^(2h−3)). The number of offsets with more than B₂ such choices is at most O_h((m+1)^(2h−3)/(B₂+1)). This fits the stated scale budget. Pick an offset remaining after both exclusions. Each surviving dangerous old choice permits at most one negative integer signed target x+y−z in A. Its source representation is unique up to ordering the positive pair. Removing the negative site z for each realized target costs at most B₂ additional deletions. For h=2 forbid all O(m) one-versus-two offset choices outright. This is covered by the first term of L_h.

All resulting h-sums with equal or different numbers of tail entries are protected by the same cancellation and rounding estimates as in the preceding theorem. If a_i≤D i^β then the new tail at its actual rank satisfies

    b_(m+i)≤hM+C_h L_h(m,B)+C_h L_h(m,B) D(i+B)^β.

The estimate records the source-index cost directly and applies as written to finite sources at every available rank. It makes no optimality assertion about the dependence on B.
