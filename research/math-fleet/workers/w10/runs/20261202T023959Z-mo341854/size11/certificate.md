# Fifteen rational reflections forming a quadratic basis of 11 × 11 matrices

For each integer \(1\le a\le 15\), form an eleven-component column vector with entries
\[
  v_{a,r}=1+(a^r\bmod 17),\qquad 1\le r\le 11.
\]
Here the residue lies in \(\{0,\ldots,16\}\). Let \(d_a=v_a^\top v_a\) and set
\[
 M_a=I-\frac{2v_av_a^\top}{d_a}.
\]
Since \((v_av_a^\top)^2=d_a v_av_a^\top\), every \(M_a\) is a rational, symmetric involution. For each \(a<b\), choose \(M_aM_b\) if \(b-a\le7\), and \(M_bM_a\) otherwise.

The identity, the 15 reflections, and the 105 chosen products are linearly independent. To verify this exactly, put \(N_a=d_aM_a\). Make a square integer matrix of order 121 whose rows are the row-major entries of \(I\), followed by the \(N_a\) in increasing order, then the oriented products of the \(N_a\) for pairs in lexicographic order. Its determinant is
\[
  50268\pmod{65521}.
\]
The modulus is prime, and each \(d_a\) is a positive integer below it. Dividing the determinant by \((\prod_a d_a)^{15}\) returns the determinant for the rational reflections and gives \(45377\) modulo the same prime. A nonzero residue proves that the rational determinant is nonzero. The 121 matrices therefore form a basis over both \(\mathbb Q\) and \(\mathbb C\).

Run `python verify.py` to reproduce the certificate. The included program builds every matrix from the displayed formula, checks each involution identity over the integers after clearing denominators, and performs modular Gaussian elimination. The 2019 source asks both for this dimension and for a construction in every admissible dimension. The all-dimensions proof is separate. An earlier project filing reported an independent construction for size 11. [Original question](https://mathoverflow.net/questions/341854/matrices-whose-pairwise-products-form-a-basis) · [Earlier size-11 filing](https://github.com/lefttosolve2/open-math-agents/pull/158419)
