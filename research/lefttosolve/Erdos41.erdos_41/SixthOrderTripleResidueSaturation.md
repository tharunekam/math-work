# Triple sums of an integer \(B_6\) row modulo every modulus

Let \(A\) be an \(n\)-site integer \(B_6\) row of diameter \(X\le Dn^6\). Then for every \(M\ge1\)
\[
                 |3A\bmod M|\gg_D \min(M,n^3).
\]
If \(M/n^3\to\infty\), all but \(o(n^3)\) of the \(\binom{n+2}{3}\) physical triple labels lie in singleton residue classes. This handles \(h=6,k=3\), one order below the floor-two-thirds criterion in *HigherSumModulusSaturation.md*.

Write \(L=1+X/M\). The primitive bound of that note at \(r=1,\ell=3\) shows that there are \(O(L^{1/3})\) unordered pairs of distinct vertices with the same residue. For \(M\ge n^3\) this is \(O_D(n)\). The residue classes consequently include at least \(c_Dn\) distinct ones, by Cauchy on their sizes. Keep one site per residue. For \(M/n^3\to\infty\) the number of discarded vertices is \(o(n)\). All claims about estimates below use \(n\) as an upper bound on the size of the surviving row.

## Proper collisions between two old pairs

Let \(R\) count oriented tuple pairs \((\{a,b\},\{c,e\})\) with four distinct surviving sites and equal pair sums modulo \(M\). Orient by the larger physical pair sum and order within each pair. A random four-colouring retains a positive absolute proportion in four designated distinct role classes, one per position \(a,b,c,e\). Let \(E\) be the size of this retained family.

With any two slots fixed, there are \(O(L^{1/3})\) possible completions in the two remaining colours. The remaining equality is either a signed difference or an unsigned sum in a fixed residue. Since all surviving vertices are distinct modulo \(M\), the pairs satisfying it form a matching between the two colours. Their actual signed or unsigned pair labels are distinct by \(B_2\). After subtracting a common residue representative and dividing by \(M\), the labels lie in an interval of diameter at most \(2X/M\). They form a \(B_3\) set of integers. Indeed equality of two three-term sums of these labels gives equality of six-term vertex sums in the original row. In the signed case interchange the two triples' negative components first. The distinct colour classes recover the two aggregate vertex multisets separately, and the matching recovers all three edge labels with multiplicity. Thus the number of unordered triple sums of this quotient set is bounded by \(6X/M+1\), giving the completion estimate.

There are at least \(E^2/n\) ordered pairs of records with the same \(a\), by Cauchy. At most \(O(E L^{1/3})\) also share one of \(b,c,e\), by the two-slot estimate. For every remaining pair of records, their displacement difference is
\[
            (b_1+c_2+e_2)-(b_2+c_1+e_1).
\]
It is a multiple of \(M\) in \([-4X,4X]\). There is at most one such good pair per value. In comparing two displays with equal signed sum, \(B_6\) identifies the two resulting six-term multisets. In each colour the signed positive and negative sites of a good display differ. Thus equality of its signed multiset difference recovers both sites separately in that colour. This determines all six displayed entries. Finally \(a\equiv c_1+e_1-b_1\bmod M\) recovers the one cancelled vertex, using residue injectivity. Hence
\[
              R\ll \sqrt{nL}+nL^{1/3}.
\]
In particular \(R=O_D(n^2)\) at \(M\ge n^3\), and \(R=o(n^2)\) at supercubic moduli.

## Passing to the full triple cloud

First count triples of three distinct surviving sites. In a modular collision, cancel the common vertex multiset and orient by physical size. If all three vertices remain on each side, every positive displacement has at most one primitive record, since equality of two such signed triple differences is an equality of ordinary six-term sums and the sides within each record have disjoint supports. There are at most \(3X/M\) positive possible displacements. If two sites remain on each side, the preceding four-distinct bound applies, with at most \(n\) possible common vertices. One residual site per side is excluded by residue injectivity. Thus the number of colliding unordered pairs among the surviving distinct-vertex triple labels is at most
\[
                  3X/M+O\bigl(n\sqrt{nL}+n^2L^{1/3}\bigr).
\]
For \(M\ge n^3\) this is \(O_D(n^3)\), and there are \(\gg_D n^3\) distinct physical labels of this type (with the constant adjusted for bounded \(n\)). Cauchy gives \(\gg_D n^3\) residue classes. For a smaller \(M\) use the multiple \(M'=M\lceil n^3/M\rceil\) between \(n^3\) and \(2n^3\). Each residue modulo \(M\) has only \(M'/M\) lifts, giving \(\gg_D M\) occupied classes.

At supercubic moduli the displayed collision count is \(o(n^3)\). Triple labels containing a discarded vertex or a repeated site number \(o(n^3)\) as well. Restoring them to the full list can spoil the singleton status of at most one previously singleton residue per restored label. This proves the full near-injectivity claim. The argument is finite and relies on actual residue recovery after cancelling the shared vertex.
