# A strict signed bound for every finite weighted template

Let p give arbitrary nonnegative weights summing to one on k colours. Sample three colours independently, treating the sampled positions as distinct. Assign score +1 to an ordinary edge, −1 to a nonfork hole, and zero to a fork. Two equal colours i and a third colour j form an ordinary edge precisely when i→j. Inherit arcs between distinct colours and introduce no arcs within one colour. Write W(p) for the expected score. For every admissible template,

    W(p) ≤ 5/9 − 1/(864 k).

This statement concerns the signed score. The established ordinary tetrahedron density question remains open.

First take pᵢ=aᵢ/M with nonnegative integer aᵢ and M≥12. Put O=Σ aᵢaⱼaₗ over distinct ordinary triples, A=Σ aᵢ²aⱼ and L=Σ aᵢaⱼ over directed arcs, dᵢ=Σ_{i→j}aⱼ, and Q=Σ aᵢdᵢ². In the M-vertex blowup the ordinary count is O+(A−L)/2 and the fork count is (Q−L)/2. A triple cannot have two fork sources. The signed count S consequently obeys

    54 S = 108 O + 54 A + 27 Q − 9 M³ + 27 M² − 81 L − 18 M.

The signed order envelope gives 54 S≤5M³−15M²+18M+10. Antisymmetry gives 2L≤M²−Σaᵢ²≤M²−M. Subtracting yields

    2(14 M³ − 108 O − 54 A − 27 Q) ≥ 3 M² + 9 M − 20.

For independent draws with replacement the expected ordinary indicator is (6O+3A)/M³ and the fork indicator has expectation 3Q/M³. Thus 5/9−W(p) is (14M³−108O−54A−27Q)/(9M³), at least 1/(6M).

For arbitrary real weights take M=72k, fᵢ=⌊Mpᵢ⌋ and r=M−Σfᵢ. Reserve fᵢ positions of colour i. When r>0, assign each remaining position an independent random colour distributed as vᵢ=(Mpᵢ−fᵢ)/r. The empirical vector q of this M-position list has denominator M, so every outcome satisfies the rational bound.

Sample three positions independently and uniformly with replacement. To obtain the exact law p⊗p⊗p, redraw the colour independently whenever a reserved random position is used again. To obtain the law whose expected score is E[W(q)], keep its first assigned colour on every use. These experiments agree unless a pair of samples selected the same random position. There are three pairs and each has coincidence probability r/M². As each triple's score lies in [−1,1], the expected-score discrepancy is at most 6r/M². When r=0 the score discrepancy vanishes. Therefore

    W(p) ≤ 5/9 − 1/(6M) + 6r/M² ≤ 5/9 − 1/(864k).

The replay independently verifies the same difference by expanding its second and third moments over all integer compositions in small rational examples. The coupling proof applies equally to irrational weights.

In particular, a signed score at least 5/9−ε requires at least 1/(864ε) colours. With equal weights the sharper direct estimate gives a gap at least 1/(6k) for k≥12. The finite arithmetic depends on the independently recorded twelve-vertex signed census and the checked all-order recurrence.
