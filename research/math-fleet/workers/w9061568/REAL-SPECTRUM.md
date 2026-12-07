# Real arrangements exclude the numerically extremal spectrum

Let S be a set of n≥6 points in the real affine plane with no five collinear. Write tᵣ for the number of exactly r-point spanned lines. Then

    14 t₄ ≤ n(n−1)−8.

This improves the integer upper bound from pair counting and Melchior by one four-line when n is congruent to 3, 5, 10 or 12 modulo 14. The improvement is finite-size; it leaves the leading coefficient at 1/14. In particular the arithmetic family n=14k+3, t₄=k(14k+5), t₂=t₄+3, t₃=0 from SharpCounts.lean cannot be realized by real points for any k≥1.

Pass to the projective dual arrangement of n lines. Its intersection multiplicities are the tᵣ, and they are at most four. It is neither a pencil nor a near-pencil: the latter would require at least n−1≥5 concurrent dual lines. This also rules out a reducible essential rank-three central arrangement: the only possible nontrivial direct-product dimensions are one and two (a near-pencil) or three factors of dimension one (three lines).

Set e=t₂−t₄−3. Melchior gives e≥0, and pair counting gives

    n(n−1) = 14 t₄ + 6 + 6 t₃ + 2e.

If e≥1 the assertion follows. If e=0, equality in Melchior implies that the real arrangement is simplicial. Geis's inequality for irreducible real simplicial line arrangements gives t₃≥4+Σ_{r≥5}(r−4)tᵣ=4, hence the stronger 14t₄≤n(n−1)−30 in this case. All projective lines counted by the dual correspond to ordinary affine spanned lines of S: after embedding an affine sample into the projective plane, its line at infinity contains none of its points. Parallel affine spanned lines remain distinct projective lines.

The accompanying standalone Lean source checks the arithmetic implication from the pair identity, Melchior and the equality-case triple bound. The projective geometry and Geis's inequality enter as cited mathematical arguments.

Sources: David Geis, Lemma 5.2(c), as presented in Piotr Pokora, *Hirzebruch-type inequalities viewed as tools in combinatorics*, Proposition 4.12. https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i1p9/pdf . For the Melchior equality characterization see also Pokora, *Extremal properties of line arrangements*, Section 3. https://dspace.uni.lodz.pl/xmlui/bitstream/handle/11089/31345/191-200-pokora.pdf
