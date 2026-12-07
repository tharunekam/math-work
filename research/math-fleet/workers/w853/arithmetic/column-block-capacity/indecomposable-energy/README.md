# Indecomposable distance permutations of bounded squared displacement

Write the distance labeling, or its inverse, as a permutation π of N=n−1 ordered locations. Its squared displacement is E=Σᵢ|π(i)−i|². Direct sums of permutations act on disjoint consecutive intervals in their natural order and add their energies. Splitting at every j for which π preserves {1,…,j} gives the unique direct-sum factorization, including singleton fixed points.

## The minimum and its extremizers

For an indecomposable block of length m≥2, let rⱼ count indices i≤j for which π(i)>j, and put aᵢ=|π(i)−i|. Exactly rⱼ edges cross the same cut in the other direction. All m−1 cuts have rⱼ≥1. Counting the unit intervals traversed by the arrows gives Σaᵢ=2Σrⱼ, hence

    E − (4m−6) = 6 Σⱼ(rⱼ−1) + Σᵢ(aᵢ−1)(aᵢ−2).

Every term is nonnegative, including the term at aᵢ=0. Thus m≤⌊(E+6)/4⌋. Equality requires rⱼ=1 at every cut and every arrow to have length one or two. The right-going arrows cover each unit interval exactly once, so their intervals form a path from the left endpoint to the right. The left-going arrows form the return path. Interior vertices lie on exactly one of the two paths because fixed points are excluded and each vertex has one incoming and one outgoing arrow. Two consecutive interior vertices cannot belong to the same path, since the other path would jump at least three. Conversely the alternating choices give the required cycles. There are exactly two extremizers for m≥3 and one for m=2.

## Counts at every order

Let Pₘ(q) count indecomposable permutations of m letters by half-energy j=E/2, with P₁=1. The half-energy equals Σ i²−Σ iπ(i), and equals the sum of the value differences over all inverted pairs. In fact swapping adjacent inverted entries b>a lowers both quantities by b−a and both vanish at the identity. When appending a value b to a prefix, charge b−a for every still unused a<b. This accounts for the inversions with b as their first entry. The subset recurrence in `spectrum.cjs` discards any proper initial interval already preserved. The independent backward implementation in the order32 directory uses the opposite end of the word and allows all permutations.

The full counts A_N(q) satisfy A₀=1 and A_N=Σₘ₌₁ᴺPₘ A_{N−m}. At exponents j≤58 (energies through 116), primitive tables through m=30 suffice by the length bound. Consequently the saved polynomials determine the counts at those energies at every order. The verifier recomputes all primitive counts, checks raw permutation enumeration on m≤9, and independently reproduces the full distribution by backward enumeration at N=9,17,24,28,31. The saved example rows use N=n−1.

For fixed j, [qʲ]A_N is polynomial in N for N≥j. Remove all singleton blocks and fix a list of b ordered nontrivial blocks of total length M and half-energy j. The singleton gaps can be filled in binomial(N−M+b,b) ways. Each block of length m contributes at least 2m−3≥m−1, so M−b≤j. The top argument is therefore nonnegative throughout N≥j, even if there are too few positions to realize the list. There are finitely many lists. The only b=j contribution is the list of adjacent transpositions, which contributes binomial(N−j,j). There is no b=j−1 term because no indecomposable permutation has half-energy 2. For j≥2 the polynomial has degree j, leading coefficient 1/j!, and coefficient −j(3j−1)/(2j!) at N^{j−1}. For j≥3 the b=j−2 contribution is 2(j−2) binomial(N−j+1,j−2), from a single extremal three-letter block.

Run `node spectrum.cjs` to reproduce the spectrum or supply an integer ambient Toeplitz order for an additional row. These counts describe permutations by energy. Their permanent comparison is a separate mathematical obligation.
