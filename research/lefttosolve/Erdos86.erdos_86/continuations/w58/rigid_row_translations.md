# Independent translations of coordinate rows

For a square-free graph \(H\subseteq Q_n\), write \(f_i(x)\) for the indicator of the edge from \(x\) to \(x+e_i\). It is invariant under \(e_i\). An independent row translation replaces \(f_i(x)\) by \(f_i(x+z_i)\), for one \(z_i\in\mathbb F_2^n\) per axis. Put \(g_{ij}(x)=f_i(x)f_i(x+e_j)\) for \(i\ne j\). A translated square is full exactly when the two corresponding parallel-pair indicators are both one. The result below concerns the **support** of this joint event. The opposite-pair residual in the accompanying notes concerns its mean.

For every sufficiently large \(n\), every square-free \(H\) has a square-free modification \(G\) whose symmetric difference from \(H\) is at most
\[
   4(1+n+\tbinom n2)\sqrt{512n}\,2^{-n/2}
\]
as a fraction of all host edges. It has the following simultaneous property for every \(i\ne j\) and translation \(h\):
\[
   \exists x\quad g_{ij}(x)g_{ji}(x+h)=1
       \quad\Longleftrightarrow\quad h\notin\langle e_i,e_j\rangle .
\]
Here the indicators refer to \(G\). Consequently its only square-free independent row translations are its global translates, with the immaterial choice of whether to flip each row's own bit. Every square-free supergraph of \(G\) also has this property.

## Planting the parallel pairs

Independently mark each possible center with probability \(t=\sqrt{512n}\,2^{-n/2}\). Color the union of their closed host balls of radius two red. On the other vertices keep the original induced subgraph; delete cross-color edges. On the red vertices restrict the following square-free graph. Give each vertex an independent uniform sign \(s_x\). The edge in direction \(i\) is present when
\[
   s_x s_{x+e_i}(-1)^{\sum_{j<i}x_j}=1.
\]
The signs multiply to minus one around every square, so the four edges cannot all be present. The two induced graphs have disjoint vertex sets, hence their union remains square-free. A prescribed matching of four edges in the signed graph is present with probability \(1/16\), since its eight endpoints are distinct.

Fix \(i,j,h\) with \(h\notin\langle e_i,e_j\rangle\). Partition the cube into cosets of the three-dimensional space \(\langle e_i,e_j,h\rangle\) and choose one representative \(x\) per coset. Ask that \(x,x+h\) both be centers and that the two \(i\)-edges on the \(ij\)-face through \(x\), and the two \(j\)-edges on its translate by \(h\), be present in the signed graph. This event uses two center bits and eight spin bits, all in that coset. All eight endpoints are in the red union if it occurs. Its probability is \(t^2/16\). Events in the \(2^{n-3}\) distinct cosets are independent, even though red balls themselves can overlap. Their joint failure probability is at most \(\exp(-4n)\). There are fewer than \(n^2 2^n\) marked triples, so all the requested pairs occur simultaneously with probability greater than \(1/2\).

The expected number of red sites is at most \(2^n t(1+n+\binom n2)\). With probability at least \(1/2\) there are at most twice this many, and every change has a red endpoint. The bound on the fraction of changed host edges follows. For \(h\in\langle e_i,e_j\rangle\), both parallel indicators are invariant under the span, and their product is zero by square-freeness. This proves both directions. All of the positive witnesses survive in every square-free supergraph.

## Classification and cost

A square-free choice of shifts must satisfy \(z_i+z_j\in\langle e_i,e_j\rangle\) for every pair: apply the property with root translated by \(z_i\). At each coordinate \(k\), all \(z_i(k)\) with \(i\ne k\) are therefore equal. Set \(z(k)\) to this common value. Then \(z_i\in\{z,z+e_i\}\), so the translated edge indicators are exactly those of one global translate by \(z\). Conversely all such choices preserve square-freeness. Whenever \(n\ge3\) the recovered \(z\) is unique at the level of the shift tuple. The property also gives that the only periods of the \(i\)-th row are \(0,e_i\): shifting that row alone leaves the whole graph unchanged only for one of those two choices. In particular there are exactly \(2^n\) feasible tuples of even translations (one for each global \(z\)), out of \(2^{n(n-1)}\) possible tuples.

Starting from an extremal source gives graphs within the displayed density error of the true maximum. Maximally adding square-free edges then gives ordinarily saturated graphs with the same row-translation rigidity and at most that much deficit. This consequence also applies when the cofinal maximum equals one half.

The edit cost has optimal exponential order for the displayed pairwise support property. Starting from the empty graph, let \(E_i\) count the retained \(i\)-edges in a graph with the property. For each fixed \(i\ne j\), the two root sets where \(g_{ij},g_{ji}\) equal one have sizes at most \(2E_i,2E_j\). Their sumset contains all \(2^n-4\) forbidden shifts. Hence \(4E_iE_j\ge2^n-4\) for every pair; summing \(E_i+E_j\ge\sqrt{2^n-4}\) over pairs gives host edge density at least \(2^{-n}\sqrt{2^n-4}\). The lower estimate here requires the pairwise property and makes no claim about the optimum polynomial factor.

For a subgroup \(K\) of even translations, the fraction of full squares in expectation under independent uniform \(K\)-shifts of the rows is exactly \(\mathbb E_{i\ne j,x,h\in K} g_{ij}(x)g_{ji}(x+h)\), since the difference of the two relevant shifts is uniform in \(K\). The exact support obstruction by itself only requires one witness per forbidden shift; it need not yield a positive limiting fraction of squares. The affine-conditioned construction gives a separate macroscopic result.

## Affine changes of coordinates in individual rows

A row in direction \(i\) lives on the quotient \(Q_n/\langle e_i\rangle\), the space of unoriented \(i\)-edges. Allow each output row to select any source direction \(a_i\), and to read it through any affine bijection between the corresponding two quotient spaces. Every such map has a lift \(T_i(x)=P_ix+t_i\) with \(P_i\) invertible and \(P_i e_i=e_{a_i}\). This follows by lifting a basis of the quotient and adding the omitted axis vector. Adding an arbitrary multiple of \(e_{a_i}\) depending on \(x\) leaves the readout unchanged.

There is a square-free modification of any given \(H\), changing at most \(O(n^{3/2}2^{-n/4})\) of the host edges, with the following property. Any independent choice of these row maps that produces a square-free graph must read all its rows through **one common cube isometry**. This includes choices that initially attempt to copy a source row more than once. If the allowed \(P_i\) are themselves coordinate permutations, the edit bound improves to \(O(n^{5/2}\sqrt{\log(2n)}\,2^{-n/2})\).

For fixed \(i\ne j\) and prescribed lifts \(T_i,T_j\), the output square at \(x\) requests two \(a_i\)-edges at \(T_ix,T_i(x+e_j)\) and two \(a_j\)-edges at \(T_jx,T_j(x+e_i)\). The union is a forest unless the four edges themselves form a single source square: a cube is bipartite and simple, and the union has at most four edges. For a forest of at most four distinct edges the switched signs are simultaneously positive with probability at least \(1/16\). Indeed on each tree one can fix the spin at one vertex and solve the prescribed edge signs uniquely for the remaining spins.

The four edges form a source square precisely when all of the following conditions hold:
\[
 a_i\ne a_j,\qquad
 P_ie_j\equiv e_{a_j}\pmod{\langle e_{a_i}\rangle},\qquad
 P_je_i\equiv e_{a_i}\pmod{\langle e_{a_j}\rangle},\qquad
 T_ix+T_jx\in\langle e_{a_i},e_{a_j}\rangle .
\]
The first three give the transverse displacements of the two parallel pairs. The last places them on the same source face. Either this holds for every \(x\), or at least \(2^{n-1}\) roots request a forest, since the last test is an affine system. Among any such roots one can choose at least \(2^n/128\) with pairwise disjoint requested endpoint sets: each has at most eight endpoints, and a given endpoint occurs at at most eight roots, by invertibility of the two lifts.

Use independent centers of density \(t=(8192 n^2 2^{-n})^{1/4}\), now thickened by closed radius-one balls. For each selected root require centers at the four specified source edge basepoints and the positive signs on the requested forest. The probability is at least \(t^4/16\) even when basepoints coincide. These sufficient events depend only on bits in the disjoint endpoint sets. A fixed non-universal pair of maps escapes all witnesses with probability at most \(e^{-4n^2}\). There are at most \(n^2 2^{2(n^2+n)}\) ordered pairs of lifts to check. The same Markov argument as above therefore preserves the edit bound \(4(n+1)t\). For coordinate permutations, only the two points \(T_ix,T_jx\) need be centers with radius-two thickening, and at most \(n^2 (2^n n!)^2\) pairs of lifts are available. Taking \(t=\sqrt{8192n\log(2n)2^{-n}}\) proves the stronger estimate in this case.

In a square-free output every pair must therefore satisfy the displayed source-square conditions at every vertex. The labels \(a_i\) form a permutation, represented by \(P e_i=e_{a_i}\). For every \(i\) one has \(P_ix\equiv Px\pmod{\langle e_{a_i}\rangle}\), by checking all the basis vectors. Evaluating the last condition at \(x=0\) shows \(t_i+t_j\in\langle e_{a_i},e_{a_j}\rangle\) for all pairs, which gives a common \(t\) modulo each row's own direction just as above. Thus the induced maps on all quotient rows are the restrictions of \(x\mapsto Px+t\). Every such common map preserves square-freeness. The same conclusion continues to hold after any square-free enlargement of the constructed graph, since every planted positive witness survives.

### Lower bounds for affine rigidity

The exponent \(1/4\) is also necessary for the affine modification starting from the empty graph. First consider the stronger pairwise property proved above: every pair of quotient maps that fails the universal source-square test has a positive witness. Write \(N=2^n\), \(S_a=\{x:f_a(x)=1\}\) and \(A_a(u)=S_a\cap(S_a+u)\). Fix two different source axes \(a,b\). For any \(u\notin\langle e_a,e_b\rangle\) and \(v\notin\langle e_b\rangle\), choose two invertible linear lifts \(P_i,P_j\) taking the two input axes to respectively \((e_a,u)\) and \((v,e_b)\). Each prescribed pair is linearly independent and extends to a basis. These two lifts fail the transverse source-square test for every choice of their translations. Holding them fixed and varying one translation through all \(h\) forces
\[
   P_jP_i^{-1} A_a(u)+A_b(v)=Q_n.
\]
Consequently \(|A_a(u)|\,|A_b(v)|\ge N\) for all these \((N-4)(N-2)\) choices. Since \(\sum_u|A_a(u)|=|S_a|^2\), one obtains \(|S_a|^2|S_b|^2\ge N(N-4)(N-2)\). Averaging over pairs as before yields host density at least \([N(N-4)(N-2)]^{1/4}/N\), asymptotic to \(N^{-1/4}\).

Even exact rigidity of entire tuples, without demanding a specific pair of rows witness each forbidden change, requires this exponential order up to polynomial factors. Restrict to independent affine bijections of each quotient row with itself, and let \(p_i=|S_i|/N\), \(p=n^{-1}\sum p_i\). If a square-free tuple must come from a common cube isometry on all quotient rows, it must here be one of the at most \(N\) common translations. Each row group has at least \(N/2\) elements, so a uniformly sampled independent tuple is square-free with probability at most \(N/(N/2)^n\). The affine group on \(Q_n/\langle e_i\rangle\) is transitive on ordered distinct pairs: translate the first point and map the nonzero difference through an invertible linear map. Thus the probability that a prescribed pair of parallel \(i\)-edges is retained is at most \(p_i^2\) (sampling two distinct row positions without replacement). Independence across rows bounds the expected number of full squares by
\[
   \frac N4\sum_{i<j}p_i^2p_j^2 \ \le\ \frac N{64} (np)^4 .
\]
For the last inequality let \(s=\sum_i p_i\) and maximize \(\sum_{i<j}p_i^2p_j^2\) over all nonnegative coordinates of fixed sum \(s\). With \(a+b\) and all other entries held fixed, the expression is a strictly convex quadratic in \(ab\). Unequal positive \(a,b\) give an interior point of its interval and cannot occur at a maximizer. With \(k\) equal positive coordinates the value is \(s^4(k-1)/(2k^3)\), largest at \(k=2\), giving \(s^4/16\). Every non-feasible tuple makes at least one square full. This gives \(p\ge n^{-1}[64(1-N/(N/2)^n)/N]^{1/4}\) for \(n\ge3\), which has exponent \(1/4\). With uniform independent translations alone, a retained parallel pair has probability at most \(p_i\). The same count bounds the expected number of full squares by \(N(np)^2/8\) and forces exponent \(1/2\) up to a polynomial factor for the corresponding exact tuple-rigidity property.

## Preserving conditioned patterns while installing rigidity

The random centers can simultaneously obey a uniform density bound on each affine flat with sufficiently large dimension. For the radius-one affine construction let \(t=(8192n^2/2^n)^{1/4}\) as above. On every fixed flat \(A\), the number of centers has binomial law with mean \(t|A|\). If \(\dim A\ge(1/4+\epsilon)n\), that mean is exponential in \(n\). The multiplicative Chernoff bound gives at most \(\exp(-t|A|/3)\) for exceeding twice the mean. There are at most \(2^{O(n^2)}\) affine flats, so the bound \(|A\cap\{\mathrm{centers}\}|/|A|\le2t\) holds simultaneously with probability tending to one. It also holds on the ambient cube; the earlier Markov bound on the edit cost can therefore be replaced by this same event. Every shifted flat has the same dimension, hence the red density on each such flat is at most \(2(n+1)t\). The same reasoning in the radius-two translation construction applies to flats of dimension at least \((1/2+\epsilon)n\), with bound \(2(1+n+\binom n2)t\).

In particular, apply affine rigidification to a source supplied by *affine_conditioned_patterns.md*. For a tagged \(k\)-face, changing its pattern requires at least one red corner. On every flat of dimension at least \((1/2+\epsilon)n\) the probability is at most \(2^{k+1}(n+1)t\), by summing over its \(2^k\) translated corner flats. This tends to zero even for \(k\le a\log_2 n\). Thus the complete conditioned local-law theorem and exact rigidity under independently chosen affine row bijections hold **in the same near-extremal graph**. In this construction no global or uniform lower bound on the mass of every individually forbidden affine pair is asserted. If such a graph is saturated by adding edges, all its rigid witnesses persist. Every conditional parallel-pair mean can only increase under this last operation, although exact pattern frequencies on individual small flats may change.

The same two-point computation gives a macroscopic statement for these independently sampled affine row maps on an arbitrary input graph. Put \(M=N/2\) and \(b_i=E_i(E_i-1)/(M(M-1))\). The expected full-square fraction is exactly \(\binom n2^{-1}\sum_{i<j} b_i b_j\). In particular, if a sequence of input densities tends to \(p\) as \(n\to\infty\), its liminf is at least \(p^4\). Indeed \(b_i=p_i^2+O(1/M)\) uniformly, the distinct-pair average differs from \((n^{-1}\sum b_i)^2\) by \(O(1/n)\), and the mean of \(p_i^2\) is at least \(p^2\). Changing a single sampled row permutation alters at most \(2/n\) of all geometric squares. McDiarmid's inequality then gives \(\Pr(|F-\mathbb E F|>s)\le2\exp(-ns^2/2)\) for the actual full-square fraction \(F\). This expected macroscopic obstruction uses the full affine group on each row; for translations the input's opposite-edge correlations matter.

### Reduction of the cofinal question

Let \(p_n\) be the unrestricted maximum square-free density and let \(p_n^{\mathrm{rig}}\) be the supremum restricted to ordinarily saturated graphs with the pairwise affine-row witness property. Applying the construction to a maximizer and saturating yields
\[
  0\le p_n-p_n^{\mathrm{rig}}\le 4(n+1)(8192n^2\,2^{-n})^{1/4}
\]
for every sufficiently large \(n\). Thus an asymptotic upper bound of one half just for this restricted class would prove the unrestricted conjecture. This is a reduction of the remaining problem, not an upper bound on \(p_n^{\mathrm{rig}}\). The sharper translation-only construction gives the corresponding reduction at error \(O(n^{5/2}2^{-n/2})\).
