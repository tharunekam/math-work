## A larger lower bound for exact covered outputs

For some absolute \(c>0\) and every sufficiently large \(n\), there is a directionally balanced square-free graph \(H\) such that no \(q\le c n/\log\log n\) coordinated isometric copies can be exactly exchanged into \(q\) covered graphs. This applies to arbitrary graph-dependent choices of isometries and arbitrary reassignment at the physical edges. The obstruction is a square receiving fewer than \(q\) occupied sides in total. A common completely empty square is a stronger requirement and is not asserted at this scale. The graphs in this proof have vacancy tending to zero. They can be chosen with a bounded exponential moment of \(|D-n/2|/\sqrt n\) on one shore, hence also admit \(O(n\log n)\) odd-square outputs by the degree sampling bound.

### Separating the pulled-back faces

Let \(g_1,\ldots,g_q\) be any tuple of cube isometries. Let \(\rho_a\) be the map from source directions to physical directions for \(g_a\). For two maps let \(k_{ab}\) be the number of physical labels where their inverse direction maps differ, equivalently the support size of \(\rho_a\rho_b^{-1}\). Set \(K=\lceil8\log_2\log_2 n\rceil\). Join two tuple positions when \(k_{ab}\le K\) and choose a spanning forest of these components. Exclude the physical labels on which the inverse maps differ across any forest edge. At most \(K(q-1)\) labels are lost. For \(q\le n/(4K)\) the surviving set \(J\) has size at least \(3n/4\). Along a forest path the inverse images of each label in \(J\) are identical. Thus, if the two physical labels of a face \(F\) belong to \(J\), the preimages of that face within a single component are parallel. Parallel cube faces are disjoint or equal.

Sample \(F=x+\langle e_i,e_j\rangle\) with the unordered labels uniform in \(J\) and \(x\) a uniform vertex. For maps in different components write \(\phi=g_ag_b^{-1}\), whose permutation part \(\pi\) has support size \(k>K\). The event that \(g_a^{-1}F\) and \(g_b^{-1}F\) meet without being equal requires that the two labels meet the support of \(\pi\); otherwise \(F\) and \(\phi F\) are parallel. This label event has probability at most \(2k/|J|\). Given the labels, intersection requires
\[
 x+\phi x\in\langle e_i,e_j,e_{\pi(i)},e_{\pi(j)}\rangle.
\]
Over \(\mathbb F_2\) the rank of \(I+\pi\) is the sum of \((\text{cycle length}-1)\) over its nontrivial cycles, hence at least \(k/2\). The probability to hit the indicated subspace of size at most 16 is at most \(16\cdot2^{-k/2}\), also when \(\phi\) has a translation part. Therefore the expected number \(B(F)\) of pairs of tuple positions with distinct intersecting preimages is at most \(Cq^2 K2^{-K/2}/n\). Here \(k2^{-k/2}\) is decreasing beyond \(K\) for large \(n\). A positive fraction of the geometrically distinct test faces have
\[
 B(F)\le C'(1+q^2 K2^{-K/2}/n).                            \tag{B}
\]
An unoriented face is counted by exactly four choices of \(x\), so this assertion holds for geometric faces. A repeated preimage is allowed without penalty. Call a distinct preimage isolated if its vertices meet no other distinct preimage. At most \(2B(F)\) distinct nonisolated preimages occur.

### A random source and its deficient squares

Fix a reference odd signing of \(Q_n\). Give even vertices independent fair signs. Independently for each odd vertex choose the fair branch with probability \(1/2\) and otherwise the optimizing branch. The first branch supplies an independent fair vertex sign. The second chooses its sign to maximize the sum of its \(n\) incident signed edges given the even signs, using an independent fair tie sign. Switch the reference by these signs, obtaining an odd graph \(H_0\). Put \(a_n=E|\sum_{i=1}^n\epsilon_i|/n\) for independent fair signs. The signed expectation of each physical edge is \(a_n/2\) by symmetry of the signed even neighbors of an odd vertex. Thus its retention probability is \(1/2+a_n/4\). The second and fourth moments of the Rademacher sum give \(1/\sqrt{3n}\le a_n\le1/\sqrt n\). Fix \(t=1/(16\sqrt n)\), independently marking each physical edge for deletion with probability \(t\).

Fix \(F\) satisfying (B). On each isolated distinct preimage prescribe an arbitrary one-edge pattern. Since its sign product is negative, a consistent assignment of its four vertex signs produces that pattern (choose one vertex sign and solve around the cycle). Force both its even signs and the fair branch and chosen signs on both odd endpoints. This event has probability at least \(1/64\), and isolated faces have pairwise disjoint vertex sets. Force all boundary edges of each of the at most \(2B(F)\) nonisolated distinct preimages to be marked for deletion. If every preimage is isolated, also delete the prescribed retained edge on one of them. The sum of the final retained sizes over the \(q\) preimages is then strictly less than \(q\), including repetitions. This sufficient event has probability at least
\[
 64^{-q}t^{8B(F)+1}=\exp[-o(n)]
\]
uniformly in the stated range: \(q=O(n/\log\log n)\), \(2^{-K/2}\le(\log_2 n)^{-4}\), and \(B(F)\log n=o(n)\). Although the optimizing signs usually depend on other neighbors, this *sufficient* event uses only the local fair signs and branches explicitly prescribed above, together with the specified independent edge-deletion marks. Its truth needs no exterior bits.

Each test uses at most \(4q\) pulled-back vertices. A given vertex belongs to pullbacks from at most \(q\binom n2\) physical test faces. Hence a greedy selection of the tests from (B) yields \(\Omega(\binom{|J|}{2}2^{n-2}/(1+4q^2\binom n2))\) tests with mutually disjoint pulled-back vertex sets, and thus independent sufficient events. The probability that none occurs for the fixed tuple is at most \(\exp[-2^{n-o(n)}]\). There are at most \(\sum_{r\le n/(4K)}(2^n n!)^r=\exp[O(n^2\log n)]\) ordered tuples. With probability tending to one every such tuple has a deficit. Any further deletions preserve it. On a deficit square, at least \(q\) physical occupancies would be required for \(q\) covered outputs.

### Exact directional balance and degree tails

Changing one even sign affects at most \(n+1\) physical counts in a given direction; changing an odd vertex's independent variables affects at most one. Bounded differences and a union over the \(n\) rows put all densities of \(H_0\) within \(o(n^{-1/2})\) of their common expectation with probability tending to one (for instance use tolerance \(n^{-1}\)). Independent thinning preserves an excess of order \(n^{-1/2}\) in every row, again with probability tending to one. Each excess is \(O(n^{-1/2})\). Remove the surplus in each direction to obtain precisely \(2^{n-2}\) retained edges. The final graph is square-free, retains all established deficits and differs from the initially odd-square graph by only \(O(n^{-1/2})\) of the host edges. Its vacancy is \(O(n^{-1/2})\).

For the optional degree-tail conclusion let \(x\) be an odd vertex. Before thinning, \(|2D_0(x)-n|\) has exactly the distribution of \(|\sum_i\epsilon_i|\) under the random source, because the odd sign only flips the entire star. Hence the expected shore average of \(\exp(\lambda|D_0-n/2|/\sqrt n)\) is bounded for any fixed \(\lambda>0\). Conditional on \(H_0\), the number of incident edges deleted by independent thinning is bounded in law by \(\operatorname{Bin}(n,t)\); its exponential moment at \(\lambda/\sqrt n\) is bounded by an absolute constant depending on \(\lambda\). Thus the expected shore average remains bounded after thinning. By Markov, a bounded shore average coexists with all the preceding high-probability events. For the last row balancing, choose a uniform surplus subset independently in each row. At a fixed vertex the deletion indicators are then independent across directions, with probabilities \(O(n^{-1/2})\). The same exponential-moment estimate gives a final realization with the required bounded shore average. Exponential moments here concern a uniform vertex of the resulting deterministic graph.

## Linear obstruction and the face-load threshold

The logarithmic loss can be removed. There are directionally balanced square-free \(n\)-cube graphs of vacancy tending to zero for which *every* exact physical exchange to covered children requires at least \((1-o(1))n\) coordinated isometric source copies. These same inputs admit \(O(n\log n)\) odd children by their one-shore degree tails. The leading lower coefficient is optimal for the necessary condition that each physical square receive at least one occupancy per child.

### Ordered directions at intersecting faces

Fix a tuple of \(q\) isometries. For a physical face choose an ordered pair of labels uniformly, a uniform root, and give each pulled-back face the induced ordering of its two directions. From repeated physical preimages keep the first representative for the geometric classification; the multiplicities remain in the final count. Call two distinct faces a bad pair if they meet and agree in neither ordered position. For a pair of tuple maps with relative permutation support \(k\), *both* physical labels must be moved to disagree in both positions. This happens with probability \(k(k-1)/(n(n-1))\). Conditional on the labels, the affine intersection bound above is \(16\,2^{-k/2}\). Thus the expected number of bad pairs is at most
\[
 \binom q2\,\frac{16\max_{k\ge0}k(k-1)2^{-k/2}}{n(n-1)}.
\]
For \(q\le n\) this is bounded by an absolute constant. On at least half the test faces the number of bad pairs is bounded by another fixed constant. A global reversal of the two physical labels makes no change to the test. Delete from this *list of test faces* every representative incident to a bad pair. Only \(O(1)\) distinct exceptional faces need be handled separately.

At a vertex, every two remaining incident faces have one equal ordered direction. Such a family of distinct ordered pairs has a shared first or shared second entry: if two differ in the second coordinate, a third disagreeing in the first coordinate would have to match both distinct second coordinates. Faces with both directions identical at the same vertex are the same geometric face. Therefore a vertex in at least two remaining faces has a unique common direction. Any edge lying in two or more distinct faces must be in that direction at BOTH endpoints. These shared edges are a matching. Every vertex in more than one remaining face lies on a shared edge, since two meeting faces with a common direction share the corresponding whole edge. A remaining face has zero, one or two shared edges. With one shared edge its opposite endpoints belong only to that face, and with two shared edges they are opposite. Let \(h_j\) count faces with \(j\) shared edges and \(s\) count the shared edges. By incidence counting \(2s\le h_1+2h_2\).

In independent fair vertex gauges, impose that all shared edges be missing; this has probability \(2^{-s}\). A face with two missing opposite edges has exactly one retained edge by odd parity. For a face with one shared edge, condition on its two endpoint gauges. The private opposite endpoints produce four equally likely edge patterns on the other three sides, and three of those have exactly one occupied edge. A face with no shared edge is isolated and has probability \(1/2\) of exactly one edge. All the necessary private choices are independent after the values at the shared endpoints are fixed. The sufficient event that every remaining face has size one consequently has probability at least
\[
 2^{-s}(3/4)^{h_1}2^{-h_0}\ge 2^{-(h_0+h_1+h_2)}\ge 2^{-q}.
\]

### Random source, exact counts and degree tails

Repeat the earlier random construction with optimizing-branch probability \(\theta=1/\log(2n)\), the rest fair. Thin with probability \(t=\theta/(16\sqrt n)\). Each row has physical retention expectation \(1/2+\theta a_n/2\) before thinning. Concentration at tolerance \(n^{-1}\) and the subsequent uniform balancing still give exact halves in every direction, as \(\theta/\sqrt n\gg n^{-1}\). The one-shore exponential moment proof is unchanged since \(\theta\le1\).

For a selected test face, require the local fair branches at all odd corners of its remaining preimages, at cost at most \(2q\) such constraints. Mark every boundary edge of the \(O(1)\) exceptional preimages for deletion, so even repeated exceptional occurrences add zero. If there is no exceptional face, also mark the single retained edge of one of the remaining faces for deletion after revealing the gauges. The latter conditional probability is \(t\) independently of the gauges. This ensures total occupancy strictly below \(q\). All conditions depend only on variables at the pulled-back vertices and their boundary edges. Their joint probability is at least
\[
 (1-\theta)^{2q}\,2^{-q}\,t^{O(1)}
       =2^{-q-O(n/\log n)-O(\log n)}.
\]
For \(q\le n(1-1/\sqrt{\log(2n)})\), the earlier vertex-disjoint test packing gives an expected number of independent witness events exceeding \(2^{\Omega(n/\sqrt{\log n})}\) for every fixed tuple. The probability of no witness is exponentially small in that last quantity, permitting the union bound over all \(\exp(O(n^2\log n))\) candidate tuples. Directional balancing can only lower face loads. This proves the linear lower bound. The final source differs from an odd-square graph on a fraction \(O(\theta/\sqrt n)\) of edges, hence its vacancy tends to zero.

### Converse for face loads alone

Let \(Z\) be the number of retained sides of a uniformly sampled square of a square-free graph of density \(1/2\), and let \(v=\Pr(Z=0)\). Then \(E Z=2\). At a fixed physical face, \(q\) independent uniformly isometric copies give independent values of \(Z\). If \(0<x<1\), the probability of fewer than \(q\) occupied sides in total is bounded by \((E x^{Z-1})^q\). The exact constraints imply \(\Pr(Z=3)=2v+\Pr(Z=1)\) and \(\Pr(Z=1)\le(1-3v)/2\). Consequently
\[
 E x^{Z-1}\le v/x+(1-3v)/2+(1+v)x^2/2,
\]
since the coefficient of \(\Pr(Z=1)\) after substitution is \((1-x)^2\). For \(v=o(1)\) and \(v>0\), put \(x=v^{1/3}\), giving \(E x^{Z-1}\le1/2+O(v^{2/3})\); at \(v=0\) there already is no deficient face. The union bound over \(\binom n2 2^{n-2}\) possible faces proves that some \(q=(1+o(1))n\) uniformly chosen copies satisfy all the face-load conditions at once. For arbitrary \(v\) the chord bound on the convex function \(z\mapsto x^z\), \(0\le z\le3\), gives \(E x^{Z-1}\le(1+2x^3)/(3x)\). At \(x^3=1/4\) the right side is \(2^{-1/3}\), yielding the unconditional \(3n+O(\log n)\) sufficient count for this one test. Satisfying all face loads leaves the simultaneous construction of actual covered children as an additional requirement.

## An additive logarithmic window and a relative vacancy bound

In the linear construction one can take \(\theta=1/n\), \(t=1/(16n^{3/2})\). Row concentration in the original switched graph still holds at tolerance \(n^{-2}\): a fixed row is a function of \(O(2^n)\) independent variables with one-variable changes at most \(n+1\) in its edge count. The resulting exponentially small fluctuations are far below the excess \(\Theta(n^{-3/2})\). Independent thinning preserves enough surplus for exact row balancing, and all balances still require only \(O(n^{-3/2})\) of host edges. For \(q\le n\) the fair-branch cost \((1-1/n)^{2q}\) is bounded below by an absolute positive constant for \(n\ge2\). On the positive fraction of test faces with boundedly many bad pairs, the sufficient event hence has probability at least \(2^{-q}n^{-C_0}\) for an absolute \(C_0\). The packing contains at least \(2^n/(C_1 n^2)\) independent tests when \(q\le n\). If \(q\le n-C_2\log_2 n\) with a sufficiently large absolute \(C_2\), the probability of failing for some candidate tuple is still \(o(1)\), even after summing \(\exp(O(n^2\log n))\) terms. Thus the exact number of coordinated copies needed merely to pass all square-load tests is between \(n-O(\log n)\) and \(n+2\log_2 n+O(1)\) on the resulting examples. For the upper bound, their vacancy is \(O(n^{-3/2})\), so \(E x^{Z-1}\le1/2+O(1/n)\) in the preceding argument. The lower bound again applies to every exact reassignment into covered outputs.

For fixed \(q\) the same graphs retain a fixed positive fraction of their initial vacancy after every coordinated exact exchange. More precisely they may simultaneously be chosen to satisfy
\[
 \overline v_{\rm out}+4\eta \ \ge\ c\,2^{-q} v_H
 \qquad(1\le q\le n/16)
\]
with an absolute \(c>0\). Here \(\overline v_{\rm out}\) is the average vacancy over all output graphs and \(\eta\) is the sum of the absolute physical edge-multiplicity discrepancies divided by \(q|E(Q_n)|\). This statement permits arbitrary outputs and all graph-dependent isometry choices.

To see this, \(\max_{k\ge0} k(k-1)2^{-k/2}<4\): the ratio of successive positive terms is \((k+1)/((k-1)\sqrt2)\), and the maximum is at \(k=6\). Thus for \(q\le n/16\) at least half of all physical faces have *no* bad pair, by the expectation bound. Fix any such face \(F\). Test its fair-branch and singleton conditions without yet revealing the thinning marks. On success, for each of the \(q\) occurrences take the indicator that its unique retained side was marked; let \(W_F\) be the average of these indicators. Put \(W_F=0\) when the sufficient conditions fail or the face has a bad pair. Given success, \(E W_F=t\), even if retained sides repeat. Its local input deficit in units of \(q\) is at least \(W_F\) after thinning and after any later deletions. Thus \(\sum_F E W_F\ge c_0 |{\cal F}|\,t2^{-q}\), where \({\cal F}\) is the set of geometric faces.

Two tests are independent if their pulled-back vertex sets are disjoint. Their dependency graph has maximum degree at most \(4q^2\binom n2\). Color it using \(L\le1+4q^2\binom n2\) colors. For \(\mu=\sum_F EW_F\), Hölder across color classes, within-class independence, and \(e^{-w}\le1-(1-e^{-1})w\) on \([0,1]\) give
\[
 E\exp\!\left(-L^{-1}\sum_F W_F\right)
 \le \exp\big(-(1-e^{-1})\mu/L\big).
\]
The probability that the sum is below \(\mu/2\) is at most \(\exp[-(1-e^{-1}-1/2)\mu/L]\), again permitting the union bound over all candidate tuples. In an exact reassignment each \(qW_F\) missing occupancies require at least as many empty output incidences on that square. For an inexact one, extra occupancies can relieve at most their own number; summing over faces charges each edge \(n-1\) times, for a normalized charge at most \(4\eta\). Finally \(v_H\le C t\), since the initial graph is odd and the number of deletions is \(O(t)|E(Q_n)|\). Taking \(q=1\) also yields \(v_H\ge c' t\): for the identity tuple, the lower bound on the averaged \(W_F\) itself holds on the final source. In particular the relative estimate concerns an actual vacancy of order \(n^{-3/2}\).

### Common empty faces on the same input

For the construction with \(\theta=1/n\) the minimum number of coordinated isometries whose copies have *no single square empty in all of them* is \((2/3+o(1))n/\log_2 n\). This is a different obstruction than total occupancy: both sharp scales occur on the same directionally balanced graph.

Indeed, for \(q=o(n)\) the expected number of bad pairs is \(o(1)\), and hence a \(1-o(1)\) fraction of the physical test faces have none. Given the local all-singleton event, mark the unique retained side in each occurrence. There are at most \(q\) different marks, so the conditional probability is at least \(t^q\). Each successful physical square is empty in *all* copies, and stays so after balancing. Therefore the disjoint-support packing and the same tuple union bound apply when
\[
 q\le\frac{n-C\log_2 n}{\log_2(1/t)+1}=
       \frac{n-C\log_2 n}{(3/2)\log_2 n+5},
\]
for a sufficiently large absolute \(C\); the factor \((1-1/n)^{2q}\) is bounded below. These high-probability events coexist with the earlier total-load and degree assertions. Conversely, for independent uniform isometries the expected number of common empty squares is \(\binom n2 2^{n-2}v_H^q\). This is below one once \(q>(n+2\log_2 n)/((3/2)\log_2 n-O(1))\), by \(v_H=O(n^{-3/2})\). The two estimates differ by \(O(n/(\log n)^2)\).