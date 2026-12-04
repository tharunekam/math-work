# Root review of residue and multiplicative-rank bounds

## Residue rank

Frozen input `../global_forcing/modular_palette.md`, SHA256 `aaf3314fbcd58d91c40fd3edc803362c18092e2cbd7ebc7e2d8be058967be20f`.

The polynomial f with one lifted representative per nonzero residue class annihilates every off-diagonal normalized squared length after reduction, while its value at zero stays nonzero. Before reduction the column expansion in z^u conjugate(z)^v has at most(k+1)² terms. The vanishing minors are expressions in the ring of normalized squared lengths, so the residue homomorphism can be applied to them without reducing the complex coordinates or the scale b. The resulting diagonal matrix forces n≤(k+1)². For one residue in odd characteristic the anchored three-vector Gram determinant has reduced value4v³, giving n≤3; in characteristic2 the general n≤4 bound applies.

For a positive rational ratio A/B, a prime dividing A+B divides neither A nor B, so evaluation at−1 is well-defined on the required localization and gives at most two residues. The corresponding n≤9 statement and the one-residue refinements are valid. For a general positive ratio, a nonunit q^h−1 lies in a maximal ideal; q remains a unit and reduces to order dividing h. The golden-ratio examples reduce to order3 in F4. The displayed monic-polynomial construction has a real root in(3/2,2) and makes all specified small-order differences units, so it correctly demonstrates a limitation without asserting any geometric realization.

Verdict: passed.

## Actual squared-distance multiplicative rank

Frozen input `../global_forcing/three_pin_multiplicative_rank.md`, SHA256 `0b1cc81a68bb8bf524a8d6b580ebec2fbf72226326120c27da1f5d0e074782dc`.

The three-pin map L is an affine isomorphism from the two spoke differences to planar coordinates. The equation |L|²=s therefore characterizes squared-spoke triples exactly, including their other two distances by subtraction. It is a nonzero degree-two polynomial with at most ten terms.

A nonconstant positive monomial curve on this surface would have one spoke diverging at zero or infinity. All ordinary distances to the fixed pins then diverge with ratio1 by the triangle inequality. The monomial formulas force equal exponents and coefficients; all three spokes would be identical for every parameter, pinning the point at the unique circumcenter and contradicting nonconstancy. This use of positivity is essential.

Each minimal vanishing block has at least two terms. Its normalized monomial ratios lie in an image of Gamma³ of rank at most3r, so the Evertse–Schlickewei–Schmidt bound applies with at most nine variables. The rank is that of the image group, not a sum over all displayed coordinates. If the combined exponent differences failed to span rank3, an integer null vector would preserve every block along a forbidden positive monomial curve. Full rank then gives at most one positive triple for each collection of normalized ratios. The coarse count10^10 B^5 and the three exceptional pins are valid.

I checked the primary ESS theorem at https://arxiv.org/pdf/math/0409604, Theorem1.1, in the earlier source audit. It allows arbitrary nonzero coefficients and gives the cited characteristic-zero rank-dependent bound.

Verdict: passed. The constants are enormous; a logarithmic multiplicative-rank requirement permits palettes of fewer than n/2 values, and does not settle the original target.
