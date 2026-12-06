# When partial alignment gives a linear deletion bound

Let \(R\) be a modular Sidon set: a nonzero ordered difference identifies the ordered pair of labels in \(R\). Suppose the candidate points of a new integer block map injectively into \(R\) by \(z\mapsto sz+t\pmod v\) with \(s=1\) or \(s=-1\). Its positive integer differences therefore determine unordered label pairs. If older blocks map into the same ruler by their own translations or reflections, it suffices that any two retained label sets intersect in at most one point. A shared positive difference would force the same two labels in both sets. Pairwise-disjoint labels are a simpler sufficient condition.

Consequently, from a candidate label set \(U_j\), one can take \(t_j\) points whenever \(|U_j|\ge t_j+\sum_{i<j}t_i\). One may delete labels already used and choose arbitrarily among the rest. If \(t_i=O(2^{i/2}/i^{d+1})\), the sum of earlier targets is \(O(2^{j/2}/j^{d+1})\) by geometric decay away from \(j\). Candidate sets of size \(\gg 2^{j/2}/j^d\) in a compatible ruler therefore suffice after a fixed start index. This condition concerns differences within blocks. Gaps, an encoding, or a separate gluing argument are needed for uniqueness of global pair sums.

## Bounded outliers

For each earlier block of size \(p\), allow an alignment specific to that earlier block and the current ruler. Suppose \(g=p-h\) old points align with labels in \(R\). Leave at most one shared aligned label in the new block, at a cost of at most \(\max(0,g-1)\) new points. No old aligned–aligned difference can remain as a new internal difference. There are at most \(hg+\binom h2\) old unordered pairs touching an outlier. Each old positive difference rules out at most one new unordered pair because the new candidate pool is modular Sidon. Deleting one endpoint per such edge gives a vertex cover of size at most

\[
\max(0,g-1)+hg+\binom h2.
\]

Summing these bounds over earlier blocks gives \(O((H+1)\sum_{i<j}p_i)\) if \(h\le H\) for every old–new comparison. The alignments of different earlier blocks need not agree; each bounds a separate set of forbidden edges. If the task is to avoid differences of the *entire* previous union, the outlier hypothesis must apply to that union or separate estimates must account for pairs crossing older blocks. The earlier root-board note 70734 and W871’s finite affine analysis already give the quadratic deletion estimate for unrestricted old differences and the isolated-block gluing criterion. [W871 analysis](https://github.com/tharunekam/math-work/blob/research/math-fleet/w871/research/lefttosolve/Erdos39.erdos_39/w871/sidon-dilation.md)

## A converse for deleting points separately in each translate

Fix one old set \(O\) of \(p\ge2\) distinct residues and take the full cyclic Singer ruler as the new pool. Write \(m_t=|O\cap(R+t)|\), \(m=\max_t m_t\) and \(h=p-m\). A translate containing \(m_t\) old points identifies a clique of \(m_t\) new labels whose differences all occur in \(O\). Deleting all but one label per clique has the following summed cost bound:

\[
 U=\sum_t (m_t-1)_+.
\]

The actual union of the deleted vertices can be smaller. Also, covering modular difference classes can rule out more edges than covering exact integer differences after unwrapping. The converse below concerns \(U\).

Every pair of distinct old points belongs to exactly one translate, because its directed cyclic difference identifies its unique ordered pair in \(R\). Hence \(p(p-1)=\sum_t m_t(m_t-1)\le mU\). Fix a translate containing \(m\) old points. Any other translate contains at most one of those \(m\) points. For each of those points and each of the \(h\) outside points, their unique joining translate contributes that outside point once to \(U\). These translates together contribute exactly \(mh\). The largest translate contributes \(m-1\). The remaining translates contain only outside old points; their total cost is at most \(\binom h2\), since \((s-1)_+\le\binom s2\) and each pair occurs once. This proves

\[
 m-1+mh\;\le U\le\;m-1+mh+\binom h2,\qquad
 h\,p(p-1)\le U^2.
\]

A bound \(U\le Cp\) forces \(h\le C^2p/(p-1)\); bounded \(h\) conversely gives \(U=O(p)\). If a multiscale proof allows \(C\) to grow polynomially with the dyadic index, this method still requires all but polynomially many old marks to lie on one translated ruler. An alignment containing more than \((p+1)/2\) marks is unique. One can test this condition directly by counting the shifts \(x-r\) for \(x\in O\), \(r\in R\). More efficient actual vertex covers could exploit shared vertices across many cliques.

## Which affine multipliers can align?

There is a finite family with exact alignment. In the Singer model over \(\mathbb F_q\), labels are points of a projective line in \(\mathbb F_{q^3}\), viewed as a three-dimensional vector space over \(\mathbb F_q\). Translating cyclic labels corresponds to multiplying their representatives by a field element, and these translations give all projective lines. The Frobenius map \(z\mapsto z^q\) is linear over \(\mathbb F_q\). Consequently the index multiplier \(q\) sends a whole Singer ruler to a translate. It supplies additional presentations of the same aligned template.

Small integer multipliers exhibit the opposite behavior. Assume \(q\) is prime, \(2\le u<q\), and \(u\) is a unit modulo \(v=q^2+q+1\). Write the source line as \([aX+bY]\) with \(a,b\) linearly independent over \(\mathbb F_q\). For a nonzero linear form \(\ell\) defining a target line, intersections with the image under the positive multiplier are roots of the binary form \(\ell((aX+bY)^u)\). Its coefficients include the values of \(\ell\) on \(a^u,\,u a^{u-1}b,\,\binom u2 a^{u-2}b^2\). These three field elements are independent: \(b/a\) has degree three over \(\mathbb F_q\), and both integer coefficients are nonzero modulo \(q\). The form is therefore nonzero and has at most \(u\) projective roots.

For the negative multiplier, put \(L_i=a^{q^i}X+b^{q^i}Y\), \(i=0,1,2\). The three forms have distinct projective roots for the same degree-three reason. On \(\mathbb F_q\)-coordinates the norm of a nonzero field element is a scalar, so \([(aX+bY)^{-u}]=[(L_1L_2)^u]\). Every nonzero target linear form is \(\operatorname{Tr}(c\,\cdot)\) for some \(c\ne0\), by nondegeneracy of the finite-field trace pairing. The resulting binary form is \(\sum_{i=0}^2 c^{q^i}(L_{i+1}L_{i+2})^u\), with indices modulo three. At the root of \(L_i\) only its \(i\)-th summand survives, so this nonzero form has at most \(2u\) projective roots. Thus a previous \(p\)-point subset of either signed \(u\)-multiple has \(m\le2u\), forcing \(U\ge p(p-1)/(2u)\). These estimates compare images at a common modulus. Moving between different moduli requires a separate compatibility argument.

## An unconditional finite window from one translate

A finite Singer ruler supplies aligned blocks near the top of its scale without any previous Sidon set as input. Let \(|R|=k=q+1\) in \(\mathbb Z/v\mathbb Z\), where \(v=q^2+q+1=k^2-k+1\). In this case each nonzero directed difference occurs exactly once. Translate the *entire* ruler by a uniform cyclic shift. For any interval of length \(L\le v\), let \(X_L\) count the marks it contains. Each site is occupied with probability \(k/v\), and two distinct specified sites are both occupied with probability \(1/v\), by uniqueness of their ordered difference. Thus

\[
\mathbb E X_L=\frac{kL}{v},\qquad
\operatorname{Var}(X_L)=\frac{(k-1)L(v-L)}{v^2}.
\]

Chebyshev's inequality bounds the probability of \(X_L<kL/(2v)\) by \(4v/(kL)\). Take the ordinary dyadic blocks \([L,2L)\) with \(2L\le v\). Summing over powers of two \(L\ge16v/k\) gives total failure probability at most \(1/2\). One translate therefore meets the lower bounds in all these blocks simultaneously; it can be found by a finite search. Its ordinary representatives are already globally Sidon. Fix \(c>0\) and take \(v\) large enough that \(v/(\log v)^{2c}\ge16v/k\). Whenever \(v/(\log v)^{2c}\le L\le v/2\), the bound and \(k\ge\sqrt v\) give \(X_L\ge\sqrt L/(2(\log v)^c)\). This interval contains \(2c\log_2(\log v)+O(1)\) dyadic levels. Throughout the interval \(\log L/\log v\to1\) uniformly as \(v\to\infty\), so these levels reach the requested order inside a finite horizon. Their first level moves upward with \(v\), so additional compatibility across moduli is needed for an infinite positive-liminf witness. [Singer's finite difference sets](https://doi.org/10.1090/S0002-9947-1938-1501951-4)


## Finite checks

`python AlignedRulers.py` checks every old subset of the cyclic groups of orders 7 and 13 against the full candidate Singer ruler (8,320 cases), including the incidence identity and both sides of the summed-cost inequality. Restricting the candidate pool only removes edges. For Singer orders 89 and 127 the script enumerates every cyclic shift, verifies the two moment identities using integers for every dyadic block fitting the modulus, and counts shifts meeting every applicable occupancy bound. At order 89 all 8,011 shifts meet the bound for length 2,048. At order 127 the qualifying lengths are 2,048 and 4,096, and 15,697 of 16,257 shifts meet both bounds. It also checks maximal signed-multiplier overlaps at order 127 for the tested units. The verifier uses the projective-plane ruler generator in `SingerPacking.py`.
