# Exact signed rectangle rank under two-sided degree quotas

W121 generation 29, Erdős 165. Auxiliary finite mathematical theorem, not a solution of the asymptotic root or a priority claim.

Let \(P,Q\) be the two sides of a pure complete bipartite graph with \(p=|P|\) split rows and \(q=|Q|\) exterior columns. In the edgewise cross-augmented split of CrossAugmentedSplitting.md write \(A_i\subseteq Q\) for the columns of sign 1 at row \(i\). Impose the surviving two-sided quota
\[
 b\le |A_i|\le q-b\quad(i\in P),\qquad 0\le 2b\le q.
\]
Let \(F\) denote the resulting augmented graph.

**Theorem.** The minimum achievable independence number over all such signings is \(\max(p,q)+\epsilon\), where \(\epsilon=1\) exactly in these cases (and zero otherwise):
* \(q>0,\ p>q,\ 2b=q\);
* \(p=q>0\) and either \(q\le3\) or \(q-2b\le1\).

In particular, a square of positive order has a rank-preserving signing under the quota if and only if its order is at least four and the permitted weight interval has width at least two. A strictly wide rectangle \(p>q>0\) has a safe signing iff that width is at least one. Strictly narrow rectangles \(p<q\) are always safe, even at exact balance. All assertions are for pure rectangles; lower obstructions transfer to ambient rectangles with the indicated local weights, whereas upper constructions need not.

## 1. A one-coordinate cover requires an extra row

For any nonempty family of rows and a coordinate \(u\), call \(u\) essential if two rows differ at \(u\) and agree at every other column. If \(s\) coordinates are essential, there are at least \(s+1\) rows. Indeed, expose those coordinates one at a time. The number of distinct restricted row patterns starts at one. When coordinate \(u\) is exposed, its witness pair has the same previous restriction and different new restriction. Every old pattern still has a lift, and this pattern has at least two lifts, so the count increases by at least one. This argument permits repeated rows and does not rely on their order. Equivalently, choose one unit-difference edge per essential coordinate: a cycle of distinct coordinate flips is impossible.

Recall the singleton obstruction from BalancedRectangleLocks.md: if
\[
 C=\bigcup_{A_i\subsetneq A_j}(A_j\setminus A_i)
\]
does not cover \(Q\), choose \(u\in Q\setminus C\), select \(u\) and one copy of every row, of label opposite its sign at \(u\). Any two chosen copies of opposite labels are nonadjacent: orient them as a 1-copy of \(i\) and a 0-copy of \(j\); then \(u\notin A_i,\ u\in A_j\), and \(A_i\not\subseteq A_j\) by noncoverage. A column of \(A_i\setminus A_j\) witnesses compatibility. Same-label copies are nonadjacent. This independent \((p+1)\)-set exists even in an ambient rectangle, since the witness columns remain.

If the quota width is zero, no proper inclusion exists. If it is one, each proper-inclusion difference is exactly one coordinate. Covering \(Q\) therefore makes every column essential and requires \(p\ge q+1\). In particular every balanced rectangle of width at most one has rank at least \(p+1\), regardless of its order. For \(p>q\), width zero likewise forces \(p+1\). The small-square obstruction is self-contained: a constant row in a pure rectangle gives its empty-neighborhood copy together with all \(q\) exterior columns (also in an ambient rectangle, when restricting to this pool). With no constant rows, at \(q=2\) every row has weight one, and at \(q=3\) every row has weight one or two, so the preceding bounds apply. At \(q=1\) all rows are constant. Finally, a uniform copy layer and all exterior columns always give the general lower bound \(\max(p,q)\).

## 2. Circular intervals: narrow rectangles and the exact excess upper bound

For \(q\ge2\), let \(h=\lfloor q/2\rfloor\). Index columns by the cyclic group of order \(q\), and use as rows the \(q\) cyclic intervals of length \(h\). All rows satisfy every permitted quota. Given a nonempty \(k\)-element column set \(U\), the number of cyclic intervals of length \(t\), \(1\le t<q\), containing it is at most \(\max(0,t-k+1)\). To prove this, the forbidden starts are a translate of \(U+\{0,\ldots,q-t-1\}\). A nonempty proper subset of a cycle grows by at least one when unioned with its shift by one (otherwise it is shift-invariant and equals the whole cycle). Iterating gives a forbidden-start count at least \(\min(q,k+q-t-1)\).

A selected row must be constant on \(U\): either \(U\subseteq A_i\) or \(U\subseteq Q\setminus A_i\). Thus for \(k\ge2\) the number of eligible rows among all \(q\) intervals is at most
\[
 \max(0,h-k+1)+\max(0,q-h-k+1)\le q-k.
\]
For the inequality, if both terms are positive their sum is \(q-2k+2\le q-k\); if only one is positive, its interval length is at most \(q-1\). If neither is positive it is immediate. Consequently for \(k\ge2\) the total rank is at most \(q\) even before counting copy-copy edges. For \(k=1\), it is at most \(p+1\) in a selection of \(p\le q\) distinct starting positions, and for \(k=0\) at most \(p\). Selecting any \(p<q\) rows therefore proves the narrow case. All \(q\) rows prove the upper bound \(q+1\) on exceptional squares. For \(p>q\) append \(p-q\) arbitrary allowed rows, each increasing rank by at most one (the old induced graph is unchanged and each new fiber is an edge), giving the required \(p+1\) upper bound for exact-balance wide rectangles. For \(q=1\) the sole square has rank two and the only narrow case is the empty row set. For \(q=0\) the fiber edges and a uniform copy layer give rank exactly \(p\).

## 3. Unit-flip row trees give safe wide rectangles

Suppose \(q+1\) rows are indexed by a tree with exactly one edge labeled by each of the \(q\) columns. Across an edge the rows differ precisely in its label. For any exterior set \(U\ne\emptyset\), keep just the edges labeled in \(U\). This forest has \(q+1-|U|\) components. Within a component all rows agree on the outside of \(U\); distinct rows have different restrictions to \(U\), because the path joining them flips each of its labels once. Eligible rows have constant restrictions on \(U\), hence at most two per component. If both exist, their row sets are nested (identical outside \(U\), respectively empty and full inside \(U\)); the smaller row's 1-copy and larger row's 0-copy are adjacent in the pure augmentation. Thus every independent set with exterior part \(U\) uses at most one row per component. Its rank is at most \(q+1\). For \(U=\emptyset\) the same bound is given by the fiber edges.

For width at least one, choose \(B\subset Q\) of size \(\lfloor(q-1)/2\rfloor\), choose \(j_0\in Q\setminus B\), and take these rows:
\[
 B,\qquad B\cup\{j\}\quad(j\in Q\setminus B),\qquad
 (B\setminus\{i\})\cup\{j_0\}\quad(i\in B).
\]
Join \(B\) to each row of the second type, and \(B\cup\{j_0\}\) to each row of the third type. This double star is a tree using every coordinate exactly once. Its weights are \(|B|\) and \(|B|+1\), both in the quota interval whenever the width is positive. This proves safe rank \(q+1\); adding any allowed rows extends the bound to \(p\ge q+1\). The construction includes \(q=1\).

## 4. Leaf extension preserves the rank bound

Here is a second useful surgery, now on signing matrices. From any pure rectangle with rank at most \(t\), add a column \(v\) on which every old row has the same value \(e\), and one row \(z\) that duplicates a designated old row \(r\) on all old columns and has value \(1-e\) at \(v\). The new rank is at most \(t+1\).

Proof: if an independent set avoids \(v\), remove its new row copy if present. The remaining set is independent in the old augmentation: old row pairs of opposite labels gain no witness from the new constant column. If an independent set contains \(v\) but not \(z\), simply remove \(v\). If it contains both \(v\) and a copy of \(z\), the latter has label \(e\), while any selected old row has label \(1-e\). Row \(r\) cannot also be selected: its old signs duplicate those of \(z\) and the new signs disagree in the wrong direction to witness compatibility of the two selected copies. Remove \(v\) and replace the selected \(z\)-copy by the \(r\)-copy of the same label. The old exterior avoidance conditions hold because \(z\) duplicates \(r\) there. Every opposite-label witness for any selected pair was on an old column, since \(v\) is avoided by each selected copy. Thus compatibility also holds in the old matrix. The old independent set has one fewer vertex; the bound follows in every case.

To construct all safe squares of width at least two, begin with the four-row safe matrix \(A_1=\{1\}, A_2=\{2\}, A_3=\{1,3\}, A_4=\{1,2,4\}\) of BalancedRectangleLocks.md. Its weights lie in \([1,3]\) and a middle weight 2 occurs. For an even square \(q=2b+2\) with weights in \([b,b+2]\) and a row of weight \(b+1\), append a constant-1 column and a leaf row attached to such a middle row. Old weights increase by one, and the new row has weight \(b+1\), so all weights lie in \([b+1,b+3]\). Next append a constant-0 column and a leaf row attached to the just-added row. Its weight is \(b+2\); other weights do not change. The result is an even square of order \(q+2\) with weights in \([b+1,b+3]\) and a middle row. Each step preserves the rank bound with the order incremented by one. Induction gives safe even squares at the maximal allowed quota \(b=q/2-1\). An odd square of order \(q+1\) is obtained from the preceding even square by one constant-0 leaf extension, using a row of weight \(b\) or \(b+1\) as parent. All weights still lie in \([b,b+2]\), contained in \([b,b+3]\), the maximal quota interval for the odd square. Any weaker quota is automatically satisfied. This completes all cases of the classification.

For completeness the base square has rank four: for \(U\) empty use fibers; for singleton \(U\), an inclusion pair crossing its coordinate forces a missing row (use \(A_2\subset A_4\) at column 1, \(A_1\subset A_4\) at columns 2 and 4, \(A_1\subset A_3\) at column 3). For \(|U|\ge2\), each singleton row with its coordinate in \(U\) is missing. If 3 belongs to \(U\), row 4 is missing; if 4 also belongs to \(U\), row 3 is missing. If 4 belongs but 3 does not, then row 3 is missing when 1 belongs to \(U\); otherwise the inclusion \(A_1\subset A_4\) prevents selecting both rows 1 and 4, neither already counted among the missing singleton rows. In each case at least \(|U|\) rows are missing.

## 5. Deletion-critical consequence and limitation

For a candidate safe split in a deletion-critical triangle-free graph, the existing two uniform-layer inequalities give each surviving row at least \(b=\max(0,d(1)-|Y|-1)\) neighbors of each sign (RobustLocalRankLocks.md). If \(P\subseteq X\) has a common full surviving exterior neighborhood \(Q\) of size \(2b+1\), with \(|P|=|Q|\), all local row weights belong to \(\{b,b+1\}\). The unit-coordinate cover theorem therefore forces an ambient independent \((|P|+1)\)-set. In particular if \(K=P\cup Q\), \(r=|P|<a\), and \(|N_H[K]\cup Y\cup X|<d(r+1)\), the mixed local extension theorem contradicts rank preservation. The analogous even exact-balance condition works for \(|P|\ge|Q|=2b>0\). This obstruction is stronger than mere equality of row weights: it forbids any width-one balanced signing for every order, even orders at which unrestricted pure rectangles admit rank-preserving signings.

No theorem guarantees these neighborhood configurations in a genuine deletion-critical counterexample. Indeed edge-critical pruning can remove twin rows entirely. The construction and classification do not determine the Ramsey asymptotic constant. The independent finite audit checks every row multiset for \(0\le q\le4,0\le p\le5\), comparing direct augmented graph deletion recursion and the independent row matching formula, and tests the explicit templates at additional orders. The companion standalone Lean candidate proves the unit-coordinate cardinal obstruction; kernel acceptance requires the pinned replay. The tree, cyclic counting and leaf-extension arguments are mathematical proofs and are not claimed kernel-formalized.
