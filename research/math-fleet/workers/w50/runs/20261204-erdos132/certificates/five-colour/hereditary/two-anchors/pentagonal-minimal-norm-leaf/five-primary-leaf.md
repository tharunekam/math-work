# A leaf at every trivalent minimal-norm centre in the fifth-primary direction case

Use the ambient norm argument's hypotheses: all equal-d displacement ratios are in μ_(2·5ᵃ), every normalized Galois diagram obeys the same physical diameter bound, and any two equal-d steps whose ratio has nontrivial 5-power order have endpoints at diameter 1 in the original normalization. Here d is the length of minimum reciprocal norm strictly greater than one. The conclusion under these inputs imposes no uniqueness condition on the diameter edge.

If a d-vertex has at least three neighbors, two of the step directions lie in the same μ_(5ᵃ) coset. Their ratio η has order 5. Indeed in an embedding sending it to exp(2πi/h) of order h≥25, the bisector centre of the pair would be more than the diameter away from its endpoints. Divide every displacement by one of the d-steps, put the centre at O=0, and apply an embedding with η=exp(2πi/5). Write λ=exp(πi/5), A=1, B=λ² and D=|1−λ²|. Then D²=(5−√5)/2<2. In this normalization the images of all site separations are bounded by D. When an automorphism fixes η, it fixes λ=−η³ and hence D.

Every d-neighbor direction u of O is now in μ10. If a signed fifth-primary root u has order with fifth-primary part 5ᵉ, e≥2, its conjugates fixing η include the full coset u·μ5. Indeed multiplication of the exponent by 1+j·5^{e−1} for j=0,…,4 fixes η and runs through all five rotations of u (choose the odd representative modulo 2·5ᵉ for a signed root). These automorphisms extend to the ambient fifth-primary cyclotomic field. Their average squared distance from A is 2: in the expansion of |A−u·ωʲ|² the two mixed sums vanish. The bound D²<2 gives a contradiction. The same averaging with target −λ will constrain outgoing directions from the third neighbor.

Among the ten possibilities u=λᵏ the only ones within D of both A and B are k=0,1,2. Therefore O has degree exactly three, and the third site is C=λ. For any d-neighbor of C write it as C+v. Its distance from O is at most D in every embedding fixing η. Applying the same five-point average, this time to the distance from −C, gives v∈μ10. To exclude all possibilities v=λᵏ except k=6, it suffices to use the single chosen small-angle embedding. The table lists a forbidden site T and the strict excess 2(|C+λᵏ−T|²−D²).

| k | T | Twice the excess |
| --- | --- | --- |
| 0,2 | O | 2√5 |
| 1 | O | 3+√5 |
| 3,9 | O | 2√5−2 |
| 4 | A | 2 |
| 5 | A | 3−√5 |
| 7 | B | 3−√5 |
| 8 | B | 2 |

At k=6 the neighbor is O itself. Thus C has exactly one d-neighbor. Distinct degree-three centres charge distinct degree-one sites since a leaf has a unique neighbor. Summing the degrees gives 2e≤2n, including every connected component, so d is a second rare distance.

The exact integer evaluator uses λʲ+λ⁻ʲ=2cos(πj/5), recording twice each trace in the basis 1,√5. The separately generated Lean proof multiplies out the complex identities as integer-polynomial identities modulo Φ₁₀, then signs the resulting real linear expressions using 1<2Re(λ)<2. The latter follows from D²<2 and the golden-ratio equation, without a trigonometry API. PentagonalOrbit independently proves the full root-of-unity mean-square identity for arbitrary order. The two source-level geometry modules have their own stock verifier. The original field-normalization hypotheses and the identification of d with the least reciprocal norm are supplied by the consuming proof.
