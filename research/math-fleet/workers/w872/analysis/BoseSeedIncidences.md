# Four-sum seed incidences in the cubic Bose–Chowla sets

Let \(A\subset[0,M-1]\) be the integer representatives of a cubic Bose–Chowla set, where \(|A|=q\) and \(M=q^3-1\). A *seed* is an unordered pair of distinct four-element subsets of \(A\) with equal integer sum. Its two sides are disjoint by \(B_3\). As \(q\) tends to infinity through prime powers, the number of seeds is

\[
\left(\frac{151}{362880}+o(1)\right)q^5 .
\]

On all but \(O(q^2)\) seeds, restrictions of other simple four-sum identities span the entire eight-dimensional seed-coordinate space. Outside \(O(q^3)\) seeds, all 56 three-label restriction types have witnesses with mutually disjoint supports outside the original seed. These two conclusions quantify how much information is available from counts and local ranks at cubic density one.

## Counting seeds in specified windows

Write \(e(t)=\exp(2\pi i t)\). For an interval \(I\subset[0,1]\), let \(J_I=\{0\le n<M:n/M\in I\}\) and put
\[
S_I(t)=\sum_{a\in A\cap J_I}e(at),\qquad
D_I(t)=\frac qM\sum_{n\in J_I}e(nt),\qquad E_I=S_I-D_I .
\]
Katz's bound for the nonprincipal cyclic coefficients of \(1_A\) is \(2\sqrt q\). Fourier inversion of \(1_A-q/M\) on \(\mathbb Z/M\mathbb Z\) therefore bounds \(|E_I(t)|\) by \(2\sqrt q/M\) times the sum over \(k\bmod M\) of \(\left|\sum_{n\in J_I}e((t+k/M)n)\right|\). On the equally spaced frequency grid, the two nearest terms are \(O(M)\), and the terms at successive distances of order \(j/M\) are \(O(M/j)\) by the geometric sum. Thus \(\|E_I\|_\infty=O(\sqrt q\log M)\), uniformly in the real frequency and the interval. The finite-field construction and character-sum reference are given in [BoseExchangeRobustness.md](BoseExchangeRobustness.md).

All norms below use probability measure on \(\mathbb R/\mathbb Z\). Integer \(B_3\) gives \(\|S_I\|_6^6\le 6q^3\) by fixing one ordered triple and permuting it. Also \(\|D_I\|_\infty\le q\) and \(\|D_I\|_2^2\le q^2/M\) by Parseval, so \(\|D_I\|_6^6\le q^6/M\).

Fix eight macroscopic intervals \(I_1,\ldots,I_8\). Integrating four \(S_{I_j}\)'s and the conjugates of the other four counts ordered equal-sum quadruple pairs in these windows. Replace the factors with their \(D_{I_j}\)'s one at a time. In each difference, take the error in \(L^\infty\), one other factor in \(L^\infty\) with bound \(q\), and six in \(L^6\) with bounds \(O(q^{1/2})\). The total change is \(O(q^{9/2}\log M)=o(q^5)\), uniformly in the windows. The model counts integer grid points in the seven free coordinates, with weight \((q/M)^8\). Since the interval and hyperplane boundaries are Riemann-null in those seven coordinates, the count divided by \(q^5\) tends to
\[
\int_{I_1\times\cdots\times I_7}
1_{I_8}(x_1+x_2+x_3+x_4-x_5-x_6-x_7)\,d x_1\cdots d x_7 .
\]
Here \(q^8/M\sim q^5\). Ordered quadruples with an internal repetition number \(O(q^3)\). Each has at most \(6q\) opposite ordered quadruples by fixing the first opposing label and using \(B_3\) on the remaining triple. A common label across sides forces identical multisets and thus accounts for only \(O(q^4)\) ordered pairs. Discarding all these cases preserves the window limit.

With every window equal to \([0,1]\), the volume is the central density of a sum of eight independent uniform variables. Reflecting the four negative coordinates converts equality to total sum four. Inclusion–exclusion for the unit cube gives
\[
\frac{4^7-8\cdot3^7+28\cdot2^7-56}{7!}=\frac{151}{315}.
\]
Each simple seed has \(2(4!)^2=1152\) ordered descriptions. Division gives the asserted unordered leading coefficient. As a separate finite check, direct enumeration of four-subsets for the canonical generators in [verify_bose_insertions.py](../turnpike/verify_bose_insertions.py) gives 272, 4,953, 37,515 and 245,988 unordered seeds at \(q=19,31,43,61\) respectively.

## Full local rank from order-four identities

We use the integer witness estimate in [BoseExchangeRobustness.md](BoseExchangeRobustness.md). Outside an exceptional set of \(O(q)\) sites, every integer \(w\in[0,M-1]\setminus A\) has at least \(c q^2\) ordered representations \(w=P_1+P_2+P_3-N_1-N_2\) with five distinct old labels, for an absolute \(c>0\). Among them any prescribed old label occurs at most \(18q\) times. For a positive occurrence, fix a second positive label and use uniqueness of a proper signed triple for the remaining entries. For a negative occurrence, fix the other negative and use \(B_3\) on the positive triple.

A fixed triple of distinct old marks belongs to at most \(2q^2\) seeds. If they are on one side, choose the fourth mark in at most \(q\) ways. Every four-subset of the resulting sum is disjoint from every other one, so there are at most \(q/4\) choices on the opposite side. For a split across sides, choose which two lie together in three ways and choose the missing pair on their side in at most \(\binom q2\) ways. The sum and the fixed opposite mark determine the three remaining opposite labels by \(B_3\).

For three sorted marks \(a_i<a_j<a_k\), the interior site \(w=a_i-a_j+a_k\) lies outside \(A\) by \(B_2\). Each such \(w\) determines its three marks. Equate two representations, move the negatives across, and apply \(B_3\). The negative differs from its own two positives and must match the opposing negative, after which the positive pairs match. Consequently at most \(O(q^3)\) seeds contain any triple whose site is exceptional.

Take any other seed and index its eight marks in increasing order. For each of the 56 triples \(i<j<k\), discard the representations of its site meeting the eight seed labels. This costs at most \(144q\) ordered choices. The rest give at least \(d q^2\) distinct neighboring simple seeds, for some absolute \(d>0\) and all sufficiently large \(q\). Divide by \(3!2!\) to forget the orders within the five exterior labels. The neighboring identity is
\[
a_i+a_k+N_1+N_2=a_j+P_1+P_2+P_3 .
\]
Its restriction to the original seed is \(e_i-e_j+e_k\). To choose one neighbor of each of the 56 types with pairwise disjoint exterior supports, forbid at most \(5\cdot55\) additional labels at each step. This still discards only \(O(q)\) choices.

The 56 restriction vectors span \(\mathbb Q^8\). Any annihilator has coordinates 2 through 7 equal by fixing \(i=0,j=1\), and coordinates 0 through 5 equal by fixing \(j=6,k=7\). The constants agree on the overlap and the triple equation makes the common value zero. The span therefore has dimension seven modulo the original seed relation. This holds on the full window distribution above, since \(O(q^3)\) exceptional seeds contribute \(o(q^5)\) ordered descriptions.

For full rank alone the number of exceptional seeds improves to \(O(q^2)\). Call a triple bad when its site is exceptional. If a root has a bad triple \(T\) and every other bad triple meets \(T\) in at least two labels, all triples of the five-label complement \(U\) are good. Their directions span \(\mathbb Q^U\) by the same argument with five sorted coordinates. For each label of \(T\), a triple containing it and two members of \(U\) is also good, so the span is all of \(\mathbb Q^8\). Thus a rank-deficient root must contain two bad triples intersecting in at most one mark. Globally there are \(O(q^2)\) candidate pairs, since the \(O(q)\) exceptional sites determine at most one triple each. Their union fixes at least five of the eight labels. Once the sides of these fixed marks are specified, the remaining at most three distinct labels have a prescribed signed sum with prescribed signs. An all-one-sign triple is recovered by \(B_3\), and a mixed triple by proper signed uniqueness. For one or two unknowns use ordinary or signed pair uniqueness. There are only constantly many side assignments, giving \(O(1)\) roots for each candidate pair.

## Iterating the incidence condition

Let \(B_0\) be the set of seeds containing a triple with an exceptional site. Starting from \(B_0\), at round \(h+1\) mark every seed of \(B_0\) and every seed with some triple type having fewer than \(d q^2/2\) neighbors outside \(B_h\). A root outside \(B_0\) marked at this round has at least \(d q^2/2\) neighbors in \(B_h\) for one type. Conversely each member of \(B_h\) has at most \(56\cdot2q^2\) incoming incidences, since the intersection with a neighboring root is exactly one triple. Hence
\[
|B_{h+1}|\le |B_0|+(224/d)|B_h|.
\]
For every fixed \(h\), this is \(O_h(q^3)\). The successive neighborhoods need not be disjoint. In choosing any fixed finite tree of such incidences one may, however, forbid the already used labels outside each current root. Excluding a bounded number of old labels removes only \(O_h(q)\) candidates of the specified type.

## A unit-separated rational countermodel

Fix a rational \(C>1\). In the integer Bose set there is at most one pair with any given positive difference by \(B_2\). Delete one endpoint from each pair at distance less than \(C\), at a cost of at most \(\lceil C\rceil-1\) old labels. A single label belongs to \(O(q^4)\) seeds. Choose its other three side labels in \(O(q^3)\) ways and the opposite side in at most \(q/4\) ways. These bounded deletions cost \(O_C(q^4)\) seeds. For any remaining root, excluding the deleted labels costs only \(O_C(q)\) neighbors of each type. Thus the full-rank and fixed-round arguments apply in the retained set after decreasing \(d\) by a fixed factor.

Send each retained label \(a\) to \(1+a/C\), in the interval \([1,N_q]\) with \(N_q=1+\lceil(M-1)/C\rceil\). The resulting rational \(B_3\) set is unit-separated, has \(m=q-O_C(1)\) marks and satisfies \(m^3/N_q\to C\). Affine scaling preserves all equal-length identities, label order, and their coefficient vectors. The normalized macroscopic window distribution is unchanged in the limit.

For integer marks in length \(N\), the elementary four-subset Cauchy bound is \(\tfrac12(\binom m4^2/(4N)-\binom m4)\), using at most \(4N\) integer four-sum slots. At nominal density \(C\) its leading coefficient relative to \(m^5\) is \(C/4608\). For every \(1<C<604/315\), the rational examples satisfy even this *numerical lower bound* on seed count, since \(4608\cdot151/362880=604/315\).

A simultaneous estimate applies to every subset of the examples whose size \(s\) tends to infinity. Before contraction, take its integer preimage \(X\subset[0,M-1]\), set \(Q=\binom{s}{4}\), and let \(r\) count its four-subset sums on \(\mathbb Z/(4M)\mathbb Z\). These sums have no wraparound. Write \(z_a=e(a/(4M))\). All \(z_a\) lie on a quarter arc and \(|\sum_{a\in X}z_a|\ge s/\sqrt2\) by projection onto its bisector. The first Fourier coefficient of \(r\) is the fourth elementary symmetric sum, up to conjugation. Its product by \(4!\) differs from \((\sum z_a)^4\) by at most \(6s^3\), the number of ordered tuples with a repetition bounded by choosing coincident positions. Thus \(|\widehat r(1)|\ge(1/4-O(1/s))Q\). Parseval at the three frequencies \(0,1,-1\) gives
\[
\sum r(t)^2\ge (9/8-O(1/s))Q^2/(4M).
\]
The seed count is \((\sum r^2-Q)/2\), and contraction preserves it. Hence for each fixed \(1<C<9/8\), every sufficiently large subset of a contracted example meets the elementary integer Cauchy demand at its contracted interval length \(N_q\).

The relaxation discards the unit lattice for the individual labels and their derived sums. If \(C=P/Q\) in lowest terms, the labels lie on \(1+(Q/P)\mathbb Z\). After the bounded deletions all but \(O(q)\) integer sites still have five-label representations, so two consecutive sites do. Cross-adding their two signed representations gives two five-term sums of retained old labels exactly one apart. The contracted five-sums are therefore \(1/C<1\) apart. Containment of the \(k\)-fold sums in an interval of length \(kN_q\) no longer supplies \(kN_q+O(1)\) possible integer values. The original labels really use nonintegral grid classes. The completion bound at the fixed frequencies \(j/P\), \(1\le j<P\), gives \(q/P+o(q)\) old marks in every residue class modulo \(P\), even after bounded deletions. This constructs an obstruction to rank, order, original-mark spacing and aggregate seed counting alone. The integer upper bound remains open.
