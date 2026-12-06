# Why thinning the constructed set cannot repair the exceptional sums

Let S be the coded-shift set from `coded-shifts.md`. Suppose a set A has ordered representation counts r_A(n) = O(log(n+2)). Then
[
 |A ∩ S ∩ [0,N]| ≤ N^{1/4+o(1)}.
]
In particular, if A also has r_A(n) bounded below by a positive multiple of log n eventually, then its overlap with S is a vanishing fraction of A in every large prefix. Discarding some elements of S while retaining only S can never produce even two-sided logarithmic bounds.

To prove this, put R = max_{0≤t≤2N} r_A(t) = O(log(N+2)). For each finite B⊆[0,N], every ordered pair from A∩B has its sum in B+B and each such sum has at most R representatives. Thus |A∩B|² ≤ R |B+B|.

Use the cover of S∩[0,N] by D∩[0,N] and the clipped translates (c_k+E)∩[0,N] for c_k≤N. There are O(log(N+2)) translates. If W_j≤N<W_(j+1), the self-sumset of each clipped piece has at most ∏_{i=0}^j(2b_i−1) ≤ 2^(2√log₂ N+2)√N elements: clipping cannot enlarge the digit alphabets, and translation changes only the location of the sums. Summing the preceding bound for the clipped pieces gives the asserted exponent 1/4 with the explicit upper bound
`(1+# {k:c_k≤N}) sqrt(R) 2^(√log₂ N+1) N^(1/4)`.
For any A with the matching lower representation bound, the sum of r_A(t) over t≤N is bounded below by a positive multiple of N log N, so |A∩[0,N]| is at least a positive multiple of √(N log N). Dividing proves the overlap claim.

More quantitatively, a proposed repair that retains K elements of S up to N must have some t≤2N with r_A(t) at least K² divided by the product of the squared number of cover pieces and the maximum of their self-sumset sizes. This applies to arbitrary supplements as well, since adding elements cannot remove representations.
