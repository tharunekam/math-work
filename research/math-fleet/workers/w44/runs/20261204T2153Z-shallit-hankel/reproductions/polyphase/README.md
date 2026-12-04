# Arithmetic constraints on a kernel supported in one residue class modulo four

Use the literal integer fixed word σ^∞(1) for σ(1)=12, σ(2)=23, σ(3)=14, σ(4)=32. Assume a nonzero rational vector annihilates the n-row shifted Hankel matrix, and its s≥4 nonzero column positions are t₀+4q₁,...,t₀+4q_s, where 0=q₁<...<q_s=r. Write the corresponding nonzero rational coefficients as c₁,...,c_s. Necessarily r≥3 and n≥4r+1.

**Theorem.** The coefficients sum to zero. Call two indices inseparable if every subset of indices whose coefficient sum is zero contains both or neither of them. At most one unordered pair is inseparable, and if such a pair exists its q-distance is at least r−1.

**Corollary for four columns.** Under the common-residue assumption a four-coordinate kernel must have coefficients proportional, up to permutation, to (1,1,−1,−1). Arbitrary four-coordinate kernels at mixed residues are not covered. The corollary also does not exclude the displayed coefficient pattern.

## Proof

For a shift k, select the first row i₀≥0 such that k+t₀+i₀ is divisible by four, skipping at most three initial rows. There are at least M=r−1 full consecutive aligned four-letter blocks within the n rows. Indeed at least n−3≥4r−2 rows remain. Put K=(k+t₀+i₀)/4. For j=0,...,M−1 the four kernel equations in that block say that a weighted sum of complete length-four substituted words σ²(w_{K+j+q_a}) is the zero row. The four possible rows are (1,2,2,3), (2,3,1,4), (1,2,3,2), (1,4,2,3). Their determinant is 10, so they are linearly independent over the rationals. For each label α separately,

    Σ_{a : w_(K+j+q_a)=α} c_a = 0.

Summing over α gives the total coefficient sum. Each label class is itself a numeric zero-sum subset. If a,b are inseparable, their parent letters coincide for all M consecutive positions j. At q-distance d≤r−2 this would give more than d consecutive matching symbols at distance d. The initial factor of length 2d+1 would have period d, a forbidden raw overlap. The complete no-overlap argument, with two independently generated finite invariant automata, is in the sibling independent-overlap and sparse-three packets. Hence d≥r−1.

Only (0,r−1), (0,r), (1,r) can have such a large distance. Any two that share an endpoint force the other two parent columns to be equal; those remaining positions have distance one, already excluded since r≥3. If the disjoint pairs (0,r−1) and (1,r) are both inseparable, the corresponding equalities hold at starting positions K,...,K+M−1 and K+1,...,K+M for the same displacement r−1. Together they give M+1≥r matching letters, also an overlap. This proves the theorem.

For four nonzero coefficients of total zero, a nonempty proper zero-sum subset cannot have size one or three. If none exists, all four coordinates are inseparable, a contradiction. Thus the four coefficients split into opposite pairs a,−a and b,−b. If |a|≠|b|, exactly these two pairs are the proper nonempty zero-sum subsets; their members are inseparable, again giving two forbidden pairs. Thus |a|=|b|, proving the corollary.

## Independent checks and scope

An independent reviewer verified the worst alignment (three skipped rows), the endpoint r=3, the two possible disjoint extremal pairs and the four-weight classification. The accompanying executable checks the finite election of near-endpoint pairs for all r=3,...,64 and all four-weight integer examples in a small symmetric range. These small controls are not used to infer the unbounded statement; it follows from the proof above. This is not a proof of nonsingularity for every shift and order.
