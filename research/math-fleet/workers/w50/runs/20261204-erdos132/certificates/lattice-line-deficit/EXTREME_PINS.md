# Near-unit distinct-distance coefficient for points on few parallel lines

Let \(P\) have \(n\ge2\) distinct sites in the Euclidean plane. Write \(D\) for its number of positive distances and \(R\) for the number realized by at most \(n\) unordered pairs. There is an absolute constant \(C\) such that if \(P\) lies on \(M\) parallel lines, then
\[
D\ge n-C(nM)^{4/5}, \qquad R\ge n/2-C(nM)^{4/5}.
\]
In particular \(M=o(n^{1/4})\) forces \(D\ge(1-o(1))n\). The result applies to every subset of \(P\), allowing a sparse exceptional set off the specified lines. Combining it with the published nondegenerate incidence bound of Raz, Roche-Newton and Sharir gives the same \(D\) coefficient, and \(R\ge(1/2-o(1))n\), if an arbitrary line contains \(h\ge n^{43/52+\delta}\) sites, for any fixed \(\delta>0\).

The general counting inequality used throughout is \(D-R\le\binom n2/(n+1)<n/2\), since each frequent length has at least \(n+1\) unordered realizations. All arguments for \(D\) may use squared distances and adjoin zero, at a cost of one label.

## Selecting widths at distinct vertical gaps

Rotate the occupied lines to horizontal. List their positive populations \(w_1\ge\cdots\ge w_M\). For each occurring nonnegative height difference \(v\), take the maximum \(Q_v\) of \(\min(w_i,w_j)\) over a pair of levels with difference \(v\), allowing the same row twice at \(v=0\). At any positive integer threshold \(s\), the heights of weight at least \(s\), minus their least height, are distinct nonnegative gaps of capacity at least \(s\). Consequently at least \(i\) distinct gaps have capacity at least \(w_i\). Sort all \(Q_v\) in decreasing order and retain the first \(M\). This assigns distinct gaps \(v_i\) to target widths \(w_i\), along with two rows both containing at least \(w_i\) sites. For \(v_i=0\) use two copies of its selected row.

## Extreme pins and hyperbola incidences

It suffices to consider \(0<\epsilon=(M^4/n)^{1/5}\le1/2\). Larger values are covered by increasing the absolute constant in the stated inequality. Discard indices with \(w_i<2/\epsilon\), at a total loss of at most \(2M/\epsilon\). For each remaining \(i\), take exactly \(w_i\) distinct sites from each of its two rows. Among the \(2w_i\) horizontal coordinates, counted with their row tags and sorted from left to right with any tie breaking, the first \(\lfloor\epsilon w_i\rfloor\) contain at least half from one row. These sites in that row form a pin set \(C_i\) of size at least \(\epsilon w_i/4\). All sites of the opposite row outside that initial segment form a target set \(A_i\) of size at least \((1-\epsilon)w_i\). Every target is weakly to the right of every pin. Even for \(v_i=0\), with two tagged copies of the same row, each \(a\in C_i\) yields exactly \(|A_i|\) different squared distances \((x-a)^2+v_i^2\), because the \(x\) in \(A_i\) are distinct and \(x-a\ge0\). A self-pair contributes only the single globally adjoined value zero.

Choose the pins \(a_i\in C_i\) independently and uniformly. Write \(S_i(a_i)\) for the \(i\)-th squared-distance set. For \(i\ne j\), equality of two labels is
\[
  (x-a_i)^2-(y-a_j)^2=v_j^2-v_i^2.
\]
The constant on the right is nonzero. Swap the two indices if necessary to make it positive, say \(c>0\). Each equality is an incidence between the fixed target point \((y,x)\in A_j\times A_i\) and the graph
\[
  x=a_i+\sqrt{(y-a_j)^2+c}.
\]
These are distinct translates of the strictly convex graph \(z\mapsto\sqrt{z^2+c}\), one per pin pair. Distinct horizontal translates after any vertical adjustment have at most one intersection, because the difference of the two functions is strictly monotone. Equal horizontal translates with different vertical shifts are disjoint. These properties also ensure at most one translate through any two distinct points. For each pin pair the number of shared values is exactly the number of target incidences, as both pinned lists are injective. Thus the Szemerédi–Trotter incidence estimate for pseudolines applies. With \(W=w_iw_j\), at most \(W\) points and \(L=|C_i||C_j|\ge\epsilon^2 W/16\) curves, it gives
\[
  \mathbb E |S_i\cap S_j|
  \le C_1\bigl(W^{2/3}L^{-1/3}+W/L+1\bigr)
  \le C_2\bigl(\epsilon^{-2/3}W^{1/3}+\epsilon^{-2}\bigr).
\]
This use of the incidence estimate does not require a restriction on the set of all ambient distances. A convenient statement of the pseudoline theorem is Theorem 2.1 of [*Additive structure in convex translates*](https://www.sciencedirect.com/science/article/pii/S019566982300207X).

Sum these expectations and use \(\sum_i w_i^{1/3}\le M^{2/3}n^{1/3}\). The elementary lower bound for a union by the sum of sizes minus the sum of pair intersections gives
\[
D+1\ge n-O\!\left(\epsilon n+M/\epsilon+
  \epsilon^{-2/3}M^{4/3}n^{2/3}+\epsilon^{-2}M^2\right).
\]
No simultaneous independence among the pair intersections is required. At our choice of \(\epsilon\), the first and third terms equal \((nM)^{4/5}\); the other two are at most constants times \((nM)^{2/5}\) and \((nM)^{1/5}\). This proves both parallel-line bounds.

## An arbitrary heavy line

Take \(h\) marked sites on a horizontal line and any \(n-h\) other points. We may suppose \(D\le n\). Denote by \(Q_2\) the number of ordered quadruples \((b,c,p,q)\) with \(b,c\) marked, \(p,q\in P\), \(\|b-p\|=\|c-q\|\), and the observers \(p,q\) at different absolute heights. Equations (5),(6) and the ensuing multiplicity estimate in Raz, Roche-Newton and Sharir give
\[
 Q_2\lesssim^* h^{1/9}n^{23/9}
        +h^{14/33}n^{76/33}
        +n^{11/3}h^{-5/3}+n^2.
\]
Here the star suppresses a fixed power of \(\log(2n)\). Their upper bound uses \(|B-B|\le2D+1\) for the marked abscissae and at most \(D+1\) squared distances between \(B\) and sites on a perpendicular line. These are \(O(n)\) under the hypothesis here. The smaller coefficient \(1/5\) in their Theorem 1 is used when they *lower* bound the nondegenerate count. We use a separate lower bound localized to thin levels. If desired, choose a line of maximum occupancy, whose size is at least the specified \(h\). [O. E. Raz, O. Roche-Newton, M. Sharir, *Sets with few distinct distances do not have heavy lines*, proof of Theorem 1, pp. 5–6](https://arxiv.org/abs/1410.1654).

For real \(t\ge1\) call an observer thin when the union of the two horizontal rows at its absolute height contains at most \(t\) sites, counting the base line once. Let \(N\) be the number of thin observers. The \(hN\) marked-to-thin distances, with zero allowed, have at most \(D+1\) labels. Cauchy's inequality gives at least \(h^2N^2/(D+1)\) equal-label ordered quadruples among them. Among equal absolute heights, once \(p\) and \(b\) have been fixed there are at most \(t\) choices of \(q\) and at most two positions for \(c\) on the line. All other coincidences contribute to \(Q_2\). Therefore
\[
 h^2N^2/(D+1)\le2htN+Q_2,
 \qquad N\lesssim nt/h+\sqrt{nQ_2}/h.
\]
The nonthin sites lie on at most \(2n/t\) actual horizontal lines, possibly both signs for each absolute height. Apply the parallel-line theorem to just these sites (the empty set is harmless). Taking \(t=n^{1/3}h^{5/9}\) yields the explicit estimate
\[
 n-D\lesssim n^{4/3} h^{-4/9}+\sqrt{nQ_2}/h.
\]
Indeed \(nt/h\) and \((2n^2/t)^{4/5}\) are of the same order. For \(h\ge n^{43/52+\delta}\), each term in \(Q_2\) is \(o(h^2 n)\), even after the logarithmic factors. The four critical exponents are \(14/17,43/52,8/11,1/2\), respectively. The other error is \(o(n)\) for \(h\gg n^{3/4}\). This proves the quantitative heavy-line claim.

The component and structured-mark arguments in STRUCTURED_GLOBAL_DENSITY.md and BOUNDED_RANK_MARKS.md give stronger frequency coefficients under their stated arithmetic hypotheses. The two assertions proved here are ordinary Euclidean mathematics. VerticalSpectrumLayers certifies the threshold selection inequality in Lean. The external incidence theorem and its application to the complete heavy-line conclusion have no stock-kernel receipt in this packet.


With maximum occupancy \(w\) on any line perpendicular to the marked line, equation (6) may be used directly with curve coincidence multiplicity at most \(2w\). The resulting upper bound is
\[
 Q_2\ll w^{1/3}h^{4/3}n^{4/3}
     +w^{2/11}h^{12/11}n^{18/11}\log^{2/11}(2n)
     +wh^2+n^2.
\]
Thus \(h\gg n^{3/4}\), \(w=o(h^2/n)\), and \(w\log(2n)=o(h^5/n^{7/2})\) suffice for the thin-group conclusion and hence the \(5/8\) bound in FOREIGN_EDGE_CHARGE.md. For this formulation choose \(t=\sqrt{h n^{3/4}}\) so that \(t\gg n^{3/4}\) and \(t=o(h)\). For example, bounded perpendicular occupancy and \(h\ge n^{3/4+\delta}\) suffice. No small-doubling hypothesis on the marked sites enters this variant.
