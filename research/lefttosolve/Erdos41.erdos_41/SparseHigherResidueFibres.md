# Higher residue fibres have sublinear total size at every short-gap scale

For any ordinary integer \(B_3\) row of diameter \(X\), let \(s_r\) be its fibre sizes modulo a positive integer \(M\), and let \(L=\lfloor X/M\rfloor\). Uniformly over all choices with \(L\to\infty\),
\[
   \sum_{r:s_r\ge3}s_r^2=o(L).
\]
In particular this controls vertices and pairs in these higher fibres. At the quadratic modulus scale on cubic-diameter rows it is \(o(n)\), even when a positive fraction of the \(n\) vertices are aliased. The quartic constructions in *SharpDoubleFibreSpectra.md* show the freedom remaining in the double fibres.

## Local statement for finite and infinite rows

Let \(M,H\) be positive integers and \(A\) any finite or infinite ordinary \(B_3\) row. Consider all three-point subsets of \(A\) contained in one residue class modulo \(M\) and having diameter at most \(MH\). The total number of distinct vertices contained in at least one such triple is \(o(H)\) as \(H\) tends to infinity, uniformly in \(M\) and \(A\). The total number of distinct unordered vertex pairs contained in such triples is also \(o(H)\). There is no bound on the locations of the triples.

To see this, put \(D=\{1\le d\le2H: Md\in A-A\}\). Each positive integer gap of an ordinary \(B_3\) row occurs once. Each Schur representation \(u+v=d\) in \(D\) comes, up to order, from splitting the unique oriented interval for \(Md\) at an intermediate vertex in the same residue class. This is the positive-gap path characterization proved in *GapPathOnly.lean*. All the same-residue vertices inside this interval scale to an ordinary \(B_3\) row in \([0,2H]\). If there are \(m\) such vertices, their \(\binom{m+2}{3}\) unordered sums lie in an interval of length \(6H\); thus \(m=O(H^{1/3})\). It follows that \(D\) has \(O(H^{4/3})=o(H^2)\) ordered Schur triples.

Embed the labels in the cyclic group of order \(6H+1\). In this group the previously counted integer solutions are precisely the solutions to \(u+v=w\) with all three labels in \(D\). The arithmetic removal lemma, applied to \(D,D,-D\) and then taking the union of the three deletion sets back in \(D\), gives \(E\subseteq D\) of size \(o(H)\) such that \(D\setminus E\) is sum-free. Its uniformity in the inputs gives the asserted uniformity here. See Green's arithmetic removal lemma, or Král', Serra and Vena, *A combinatorial proof of the Removal Lemma for groups*, Theorems 1–2.

For each residue class write its positions as integer quotients after subtracting a fixed representative. Partition these quotient lines into consecutive intervals of length \(2H\). In any cell with \(s\) vertices, remove the edges whose quotient labels lie in \(E\). The graph of surviving edges is triangle-free: any three ordered vertices in a triangle would have their two short gaps add to their long gap. By Mantel's theorem at least \(\binom{s}{2}-\lfloor s^2/4\rfloor\) edges are removed. Removed edge labels over all cells are distinct. For each \(s\ge3\) the deficit is at least \(s^2/9\); for \(s=3\) it is one. Therefore the sum of \(s^2\) over all cells with at least three vertices is \(o(H)\). Apply the same reasoning also with all cell boundaries shifted by \(H\). Any chosen triple with quotient span at most \(H\) is contained in a cell of at least one of these two partitions: take the block of \(H\) consecutive integers containing its least entry, and its union with the next such block. Counting both partitions proves the local statement. Applying it or the same Mantel argument to an entire finite residue fibre when \(H=L\) gives the displayed global estimate.

## No universal polynomial improvement

There are finite ordinary \(B_3\) rows with \(H^{1-o(1)}\) different three-point fibres of quotient span at most \(H\) at a suitable modulus. Take a Behrend three-term-progression-free set \(T\subseteq[1,N]\) of size \(N\exp(-O(\sqrt{\log N}))\), put \(K=10N\), and for each \(t\in T\) use a three-site fibre with quotient positions
\[
    0,\quad K+t,\quad 4K+2t .
\]
Its positive gaps are \(K+t,3K+t,4K+2t\). All are globally distinct. The separation of the three numerical bands makes the only possible Schur relation \((K+t)+(3K+u)=4K+2v\); the progression-free property forces \(t=u=v\).

It remains to realize these fibres without any cross-fibre triple collisions. Choose different tags \(r_t\) forming a finite ordinary \(B_3\) set of nonnegative integers, and take \(M>3\max_t r_t\). Replace each quotient position \(x\) in its marked fibre by \(Mx+r_t\). A triple equality modulo \(M\) identifies the multiset of its tags by ordinary \(B_3\). Cancel all common sites on the two sides and pair the remaining terms within the same tag. Equality would give a vanishing sum of at most three nonzero signed quotient gaps. One cannot vanish; two must cancel the same globally unique edge in opposite directions, requiring a site on both sides. A three-gap relation must be the one triangle of a single fibre, whose middle vertex would occur on both sides. Both cases contradict the initial cancellation. This proves the required ordinary \(B_3\) property. With \(H=4K+2N\), all the indicated vertices have a qualifying triple, and their number has the stated lower bound. This example places no critical-diameter requirement on the full row.

https://iti.mff.cuni.cz/series/2008/385.pdf
