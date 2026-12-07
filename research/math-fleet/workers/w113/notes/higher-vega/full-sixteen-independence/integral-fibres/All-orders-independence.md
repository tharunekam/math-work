# Minimum independence number at every order

For every positive integer \(n\), the least independence number among the \(n\)-vertex graphs admitting a homomorphism to the original 16-site Vega graph is
\[
\boxed{\left\lceil\frac{21n}{62}\right\rceil}.
\]
A complete blow-up of the template attains this integer for every \(n\). For every \(n\ge60\) the attaining blow-up can use all 16 sites. The cutoff 60 is sharp because no attaining 59-vertex blow-up can use all the sites.

**Lower bound.** Let \(z_i\) be the fibre sizes of a homomorphism from \(H\) to the template. If \(A\) is the template adjacency matrix, the inverse image of each vertex neighborhood is independent. Thus every coordinate of \(Az\) is at most \(\alpha(H)\). The positive integer vector \(q=(1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1)\) has total 62 and satisfies \(Aq=21\mathbf1\). Symmetry gives \(62\alpha(H)\ge q^TAz=21n\). Integrality gives the stated lower bound.

**Attainment.** For every \(1\le b\le21\) there is an explicit template capacity vector with \(3b-1\) vertices and independence number \(b\). The seven additional vectors for \(b=1,\ldots,7\) appear in the verification script. For \(b=8,\ldots,21\), use the original 14 generator vectors, ending with \(q\). Each vector passes all 30 maximal independent-set inequalities. [Seven additional witnesses](verify-all-orders.mjs) and [original fourteen witnesses](summary.json).

Write \(n=62h+r\), with \(0\le r<62\). For \(r>0\) put \(b=\lceil21r/62\rceil\). If \(b\le20\), then \(r\le\lfloor62b/21\rfloor=3b-1\). If \(b=21\), the vector \(q\) has 62 vertices. In either case, delete enough vertices from the indicated blow-up to leave exactly \(r\), keeping independence at most \(b\). For \(r=0\) choose the zero vector. Add \(h q\) to these 16 class sizes. Every independent-set weight adds, so the resulting complete blow-up has at most \(21h+\lceil21r/62\rceil=\lceil21n/62\rceil\) independent vertices. The lower bound forces equality.

**Positive fibres.** If \(n\ge62\), the construction contains at least one positive copy of \(q\). For \(n=60,61\), remove two or one vertices from a seven-vertex class of \(q\). All classes stay positive, and the lower bound still forces independence 21. For \(n=59\) the optimum is 20. The original exact slack enumeration found four feasible labelled vectors at \((59,20)\), all missing a site. A surjective homomorphism would give another admissible 16-positive vector, which the enumeration excludes. [Exhaustive generator census](Order-23.md).

Run `node verify.mjs` to reproduce the generator census, followed by `node verify-all-orders.mjs` to check every one of the 62 residue vectors explicitly against the physical graph. The last output provides the residue certificate used for arbitrary \(n\).
