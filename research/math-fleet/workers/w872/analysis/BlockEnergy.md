# Collision counts for block compression at every grid origin

Let \(A\subseteq[1,N]\cap\mathbb Z\) be a nonempty \(B_3\) set, with repeated summands allowed, and put \(m=|A|\). The following finite inequality measures how many near-equalities must occur in the original labels if their block indices have few distinct collision-free subsets. A separate construction shows that summing this inequality over scales can count exactly the same witnesses at every scale. Neither result establishes a new leading coefficient for \(f(N,3)\).

## Weighted inequality

At an integer scale \(q\ge1\), use all grid origins \(s=0,\ldots,q-1\). Write

\[
 b_{q,s}(a)=1+\left\lfloor\frac{a-1+s}{q}\right\rfloor,
 \qquad L_{q,s}=b_{q,s}(N).
\]

Let \(\mathcal P\) consist of unordered pairs \(P=\{U,V\}\) of nonempty multisets of labels in \(A\) of the same size \(h(P)\in\{1,2,3\}\), whose supports are disjoint. Put \(d(P)=|\sum U-\sum V|\). This is positive by the \(B_3\) property, padding both sides with the same labels if \(h<3\). Let \(S(P)\) be the union of the two supports, and let \(K_q(P)\) be the fraction of the \(q\) origins for which the sums of the block indices of \(U,V\), including multiplicities, agree.

For arbitrary inclusion probabilities \(0\le p_a\le1\),

\[
 \sum_{P\in\mathcal P} K_q(P)\prod_{a\in S(P)}p_a
 \ \ge\ \sum_{a\in A}p_a-\frac1q\sum_{s=0}^{q-1}f(L_{q,s},3).
 \tag{1}
\]

The product uses each distinct label once even if a summand is repeated. The following explicit upper estimate on the kernel gives a necessary inequality involving only the true integer gaps:

\[
 K_q(P)\ \le\
 \max\left(0,1-\frac{\lceil d(P)/h(P)\rceil}{q}\right).
 \tag{2}
\]

For an extremizer at a regularized record \((K,N)\) in the notation of W34, the last average in (1) is at most

\[
 \frac{m}{q}\sum_{s=0}^{q-1}
 \left(\frac{L_{q,s}+K}{N+K}\right)^{1/3}.
 \tag{3}
\]

In particular each nonzero gap is absent from at least one origin. For a common probability \(p\) and \(q\ge2\), the sum of \(p^{|S(P)|}\) over pairs occurring at some origin is at least \(q/(q-1)\) times the right side of (1). Equations (1) and (2) may also be summed over any finite list of scales with nonnegative weights. Each pair must then be charged by the sum of its kernels.

### Proof

Independently keep label \(a\) with probability \(p_a\). At a fixed origin, delete one present label from each surviving colliding pair of multisets, skipping pairs already destroyed. The number of deletions is at most the number of pairs present in the initial sample. The map on the remaining labels is injective by the absence of a collision of size one. Equal block sums for distinct triples of remaining labels would, after canceling the common labels, give a surviving pair of size at most three. Thus the image of the remaining set is \(B_3\) and has size at most \(f(L_{q,s},3)\). Expectation followed by averaging in \(s\) gives (1). Each \(1\le L_{q,s}\le N\), so the record comparison gives (3).

Orient a pair so that \(d=\sum U-\sum V>0\), and write \(Z_s=\sum b_{q,s}(U)-\sum b_{q,s}(V)\). For every integer \(x\) we have \(\sum_{s=0}^{q-1}\lfloor(x+s)/q\rfloor=x\), by writing \(x\) as quotient times \(q\) plus remainder. The terms from the block origins and the common multiset size cancel, so \(\sum_sZ_s=d\). For any two origins \(s<t\), each block index increases by either zero or one. It follows that \(-h\le Z_t-Z_s\le h\). If some \(Z_s=0\), every \(Z_t\le h\), so

\[
 d\le h\,|\{t:Z_t\ne0\}|.
\]

This proves (2); if no origin has a collision its kernel is already zero. A separate offset-sum bound gives \(d\le h(q-1)\) whenever there is a collision. In rank one (2) is exact: a pair at distance \(d<q\) shares a block at precisely \(q-d\) origins. The positive differences of a \(B_3\) set are unique, so for constant \(p\) the entire rank-one contribution to (1) is at most \(p^2(q-1)/2\).

## Collision multiplicity already forced at cubic density one

Take any sequence with \(m\to\infty\) and \(m^3/N\to1\), such as the classical Bose–Chowla interval constructions. Counting unordered triple sums gives \(\binom{f(L,3)+2}{3}\le3L-2\), hence \(f(L,3)\le(18L)^{1/3}\). At any fixed \(q>18\) and every origin, a maximal family of pairwise label-disjoint colliding witnesses has at least

\[
 \frac m6\left[1-(18/q)^{1/3}-o(1)\right]
\]

members. Indeed deleting their union leaves a collision-free remainder by maximality, their supports each have at most six labels, and \(L_{q,s}=N/q+O(1)\). The conclusion holds simultaneously for any fixed finite set of such scales, without using extremality or a record hypothesis. If one uses the prior White estimate \(f(L,3)\le(2/c)^{1/3} L^{1/3}+o(L^{1/3})\), the same argument replaces 18 by \(2/c<4\) and applies to every fixed \(q\ge4\). Linear witness multiplicity at these scales is therefore compatible with cubic density one. This last argument concerns each scale separately.

## Exact scale-reuse construction

Fix \(R\ge1\) and \(Q\ge2\). There is an integer \(B_3\) set on \(6R\) positive labels with \(R\) pairwise disjoint six-label witnesses of true gap one. For every \(2\le q\le Q\), at each origin except \(s=q-1\) the *entire* family of reduced colliding pairs is precisely those \(R\) witnesses. At the one exceptional origin the family is empty.

Use \(5R\) independent formal coordinates \(e_{j,i}\), grouped into \(R\) packets of five. In packet \(j\) take the five basis vectors and the sixth vector

\[
 e_{j,1}+e_{j,2}+e_{j,3}-e_{j,4}-e_{j,5}.
\]

The integer kernel of the map from label multiplicities to the formal vectors is generated by the packet relations \((1,1,1,-1,-1,-1)\), each supported on its own packet. Consequently, a nonzero kernel element of \(\ell^1\)-norm at most six is exactly one packet relation up to sign. Embed the vectors in the integers by evaluating their coordinates at successive powers of ten. For comparisons between at most three labels on each side, every coordinate of the difference has absolute value at most six. Successive reduction modulo ten therefore preserves all such equalities. Add a common integer to all encoded labels to make them positive; call the resulting labels \(c_i\). Their equal-length relations of lengths at most three are still exactly the stated packet relations after cancellation.

Choose \(H=4\operatorname{lcm}(2,\ldots,Q)\). Replace \(c_i\) by \(a_i=1+Hc_i+\delta_i\), where \(\delta_i=1\) for the sixth label of every packet and \(\delta_i=0\) otherwise. Equality of two fine triple sums would force equality of their coarse \(c\)-sums, since the discrepancy in the tag sums has absolute value at most three and \(H>3\). Each nontrivial packet relation has unequal tag sums, so the resulting set is \(B_3\) and every intended packet has true gap one.

For every indicated scale, \(q\mid H\) and \(H/q\ge4\). At origins \(0\le s<q-1\), all compressed labels are \(1+(H/q)c_i\), giving exactly the packet collisions. At \(s=q-1\) they are \(1+(H/q)c_i+\delta_i\), which have no collisions by the same separation and tag argument. In particular (2) is exact for these six-label pairs at arbitrarily many scales simultaneously. This example has large diameter for its size. It rules out automatic disjointness of witnesses across scales for general \(B_3\) sets; it does not supply an extremal record or refute a density-sensitive improvement.

## Relation to existing estimates

W34's `W34RecordPerturbation.half_record_obstruction` forces a close pair on every sufficiently large subset for one halving. Its documentation already gives the vertex-cover and greedy matching consequences. `W34BalancedRounding.two_halvings_force_opposite_collisions` obtains distinct collisions under two complementary halvings. The w872 quotient lemma retains the exact compressed sum at any fixed integer scale. Equations (1) and (2) quantify the contributions by support and true gap across all grid origins.

W34's short-difference argument bounds local counts of pair differences and pair sums; it does not bound the weighted six-label sum on the left of (1). To draw a density conclusion from (1), one would need an upper bound on its higher-rank contributions for actual dense records that is smaller than the positive deficit in (1). The scale-reuse calculation shows why counting the same six labels afresh at each scale cannot supply that bound.
