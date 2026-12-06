# Rational cofactors of a signed nine-row product

Write a sign row of weight \(w\) as \(F_w(X^w)\), with constant coefficient one. In Newman's nine-row problem let \(G_h=\prod_{w\ne h}F_w(X^w)\) be the product after omitting weight \(h\).

* If \(G_h\) is the reciprocal of an integer polynomial, the respective upper bounds on the last possible ternary degree for \(h=1,\ldots,9\) are \(68,21,21,18,22,21,18,18,21\).
* If \(G_1=N/D\) is rational in reduced form with \(D(0)=1\) and \(\deg N\le6\), the full product has a coefficient outside \(\{-1,0,1\}\) by degree 69. This bound is sharp. Consequently any solution of the original problem whose eight higher rows have a rational product must have \(\deg N\ge7\).

The individual higher sign rows are unrestricted. The statements include aperiodic rows if their aggregate has the specified rational form.

## Denominator spectra

The coefficient sequence of rational \(G_h\) spans a finite-dimensional rational vector space under shifts. Choose finitely many evaluation coordinates giving an injective map of this space into \(\mathbf Q^r\). The shifts have integral coordinates and generate a subgroup of \(\mathbf Z^r\). Thus the shift operator preserves a full-rank, finitely generated lattice and its characteristic polynomial is monic integral. The coefficients have polynomial growth, being bounded by the unsigned eight-weight partition counts. Each shifted basis vector has polynomial growth in all the chosen coordinates. The powers of the shift operator are polynomially bounded, so its eigenvalues have modulus at most one. Its nonzero eigenvalues are roots of unity. Indeed the monic polynomials formed from all conjugates of an eigenvalue raised to successive powers have bounded integer coefficients. The powers therefore take values in a finite set of roots. Every pole is consequently a root of unity. The reduced denominator is a product of cyclotomic polynomials normalized to constant coefficient one, and \(N=DG_h\) is integral.

Modulo two, every raw sign becomes one and hence
\[
 \overline D=\overline N\prod_{w\ne h}(1-X^w).
\]
For odd \(d\), the reduction of \(\Phi_d\) has simple roots of exact multiplicative order \(d\). Distinct odd orders have disjoint roots. The reductions of \(\Phi_{2^j d}\) are powers of \(\Phi_d\) with respective multiplicities \(1,1,2,4,8,\ldots\). For the eight higher weights, the baseline aggregate multiplicities on odd orders \(1,3,5,7,9\) are \(20,4,1,1,1\). If \(\deg N\le6\), the excess multiplicities \(e_d\) are nonnegative with \(\sum_d e_d\varphi(d)\le6\). Only the five listed odd orders have totient at most six. This gives 22 aggregate profiles and 1,374,208 integral denominator spectra. The leading integer coefficients of \(N\) can be even.

## Finite verification

The verifier multiplies the eight raw rows through degree eleven. There are 104 distinct coefficient words for \(G_1[0..6]\) and 12,608 for \(G_1[0..11]\). For a denominator and a degree-six word, each later coefficient of \(G_1\) is forced by \([X^n]DG_1=0\) for \(n>6\). The verifier checks these values through eleven in the trie of actual coefficient words. It reconstructs \(N=(DG_1)_{\le6}\) for every surviving pair, leaving 433,008 pairs. Keeping nonreduced pairs and dropping higher-row restrictions after degree eleven enlarges the search.

For each pair the verifier applies \(DC=NF_h(X^h)\), where \(C\) is the full product. At degree \(n>0\) the unknown host coefficient is either sign for \(h\mid n\) and zero otherwise. The recurrence tries every permitted choice and retains every ternary output coefficient. These 433,008 searches visit 18,532,120 nodes and all end by degree 69. The reciprocal-only tests use \(N=1\) and the eight-weight baseline associated with each omitted \(h\). For \(h=1\) the first three higher-row coefficients give the preliminary filter \(D_1=0,\ |D_2|=|D_3|=1\). The recorded bounds for \(h>1\) are scalar upper bounds.

For sharpness when \(h=1\), the verifier independently reconstructs a genuine flat product through degree 68 using integer convolution. Its eight geometric ratios in weight order are \(+,+,-,+,-,+,-,+\) and the entire first row is in the verifier.

Run `node rational-eight-cofactor.js` and compare its output with `rational-eight-cofactor.json`. Coefficient arithmetic is range-checked or uses BigInt. Rational cofactors with larger reduced numerators and nonrational cofactors remain open.
