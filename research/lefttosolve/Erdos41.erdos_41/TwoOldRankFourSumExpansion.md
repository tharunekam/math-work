# Four-sum labels across two independent ranges of old ranks

Let \(A\subset\mathbb Z\) be \(B_3\). Take four pairwise disjoint finite sets \(B_1,B_2,H_1,H_2\subset A\). Put \(Q=H_1+H_2,\ q=|H_1||H_2|,\ m=\min(|H_1|,|H_2|)\). For **any** nonempty \(P\subset B_1+B_2\) put \(p=|P|\). For nonempty high sets,
\[
 |P+Q|\ \ge\ \frac{p q^2}{q+(p-1)m}
 \ \ge\ \tfrac12 q\min\bigl(p,\max(|H_1|,|H_2|)\bigr).
\]
This estimates the actual integer support even when both old coordinates range over much smaller sets than either high coordinate.

## An exact bound on intersections of translates

The coloured pair-sum representations in both \(P\) and \(Q\) are unique by \(B_2\). For distinct \(u,v\in P\), a common point of \(u+Q,v+Q\) determines one quadruple \(a+b-c-e=v-u\) in \(H_1,H_2,H_1,H_2\), respectively. One cannot have \(a=c\) or \(b=e\). For example \(a=c\) gives \(u+b=v+e\), an equality of triples on substituting the old pair sums. The disjoint colours force \(b=e\), contrary to \(u\ne v\).

No two quadruples of this displacement can use the same \(a\). Such quadruples give
\(b+c'+e'=b'+c+e\). The unique \(H_1\) vertex gives \(c'=c\); then the \(H_2\) pair sums give \(\{b,e'\}=\{b',e\}\), and \(b\ne e\) forces \(b=b',e'=e\). The same argument applies to each of the four fixed positions. Hence
\[
              |(u+Q)\cap(v+Q)|\le m .
\]
For \(r(t)=|\{u\in P:t\in u+Q\}|\), the first moment is \(pq\), while the second is at most \(pq+p(p-1)m\). Cauchy gives the stated bound.

Conversely, if all four-sums occupy an interval of \(L\) integers then
\[
 \sum_{u\ne v\in P}|(u+Q)\cap(v+Q)|
       \ \ge\ p^2q^2/L-pq .
\]
In particular if \(q^2\ge\gamma m L\) and \(p\ge 2L/q\), at least a \(\gamma/4\) fraction of the ordered distinct old pair-label pairs have at least \(\gamma m/4\) distinct common translated labels (one may decrease \(\gamma\) to at most 1). For each such pair of old labels and displacement, the high quadruples use each site at most once in each of its two possible positions. Greedily retaining quadruples with no site shared in either position keeps at least one in five: each of the four vertices can conflict with at most one other quadruple.

## Simultaneous ages at every cubic scale

Assume \(0\le a_1<a_2<\dots\) enumerates \(A\) with \(a_n\le Dn^3\) for all sufficiently large \(n\). Colour the ranks cyclically in four colours, using the last two for \(H_1,H_2\) on ranks \([n/2,n]\). Both high sets have size comparable to \(n\). Use the first two colours in geometric rank intervals \([2^j,2^{j+1})\), restricting both indices to \(3\log_2 n/5\le j\le 4\log_2 n/5-1\). Every old set has at least a fixed multiple of \(n^{3/5}\), so each old-bin pair produces \(p\gg n^{6/5}\). The old and high sets are disjoint, including when the old rank intervals coincide. Each bin pair therefore produces at least \(c n^3\) actual four-sum labels, with \(c>0\) absolute, for every sufficiently large rank \(n\).

There are \(J^2\asymp(\log n)^2\) ordered pairs of old rank bins, and at most \(4Dn^3+1\) possible physical labels. Counting incidences shows that at least \(c_D n^3\) labels each admit a representation for at least \(c_D J^2\) different ordered bin pairs. At any one such label, all the chosen representations are mutually vertex-disjoint: if two share a vertex, cancelling it equates two three-term sums; \(B_3\) and the four colours recover the same entire representation. The quantitative conclusion applies at every sufficiently late prefix. At a solitary good prefix the same rank-bin proof also applies; positive lower cubic density supplies all prefixes.

This gives a scalar witness for the growth of lifted sums. On a rank \(i\) vertex set the score equal to \(\lfloor\log_2 i\rfloor^2\) in colour one, \(\lfloor\log_2 i\rfloor\) in colour two, and zero in the high colours. Scores \(j^2+k\) distinguish the displayed bin pairs for each fixed \(n\): consecutive squares in that range differ by more than the entire range of \(k\). Thus there are \(\Theta_D(n^3(\log n)^2)\) actual pairs (physical sum, integer score) among all positively oriented rainbow four-tuples in the first \(n\) sites. The upper bound follows from the score range and physical diameter. In particular the number of attained scores per physical sum is of order \((\log n)^2\) on a positive proportion of all possible labels at every sufficiently late scale.

The expansion estimate also holds for arbitrary partitions, without geometric rank labels. Partition two old colour classes of size comparable to \(n\) into blocks of sizes between \(\sqrt n\) and \(2\sqrt n\), discarding a final incomplete block if needed. There are \(\asymp n\) block pairs and each attains \(\gg n^3\) physical labels. A positive fraction of the ambient labels therefore admit \(\gg_D n\) different ordered block signatures at once. This order cannot be improved for a single label, since its distinct representations are disjoint. These are necessary conditions; they do not resolve the unrestricted existence question.
