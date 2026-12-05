# The sharp leading constant for shared vertices at a fixed translation

Let \(Q_1,Q_2,Q_3\) be pairwise disjoint subsets of an integer B₃ set \(A\), each of size at most \(m\). Let \(B(t)\) count the integers \(z\) for which \(z,z+t\) are colored triple sums and their unique colored representations have a common vertex. For every \(t\ne0\) one has
\[
 B(t)\le \begin{cases}
 m^2,&t\in A-A,\\
 m\lfloor(3m-1)/2\rfloor,&t\notin A-A.
 \end{cases}
\]
The universal leading constant \(3/2\) is sharp. This improves the bound in *TypicalDisjointPatterns.md* without changing its consequences concerning positive frequencies.

If \(t=b-a\) is a single old nonzero difference, its oriented endpoints are unique by B₂. As in the two-color argument, cancel any shared vertex of the triples. Equating the resulting three-term multisets after adding \(a,b\) shows that the two triples differ *only* at one coordinate, where the vertices are \(a,b\). Such triples can exist only if \(a,b\) belong to the same color, whose position is now determined. The two other coordinates give at most \(m^2\) choices.

Suppose now \(t\notin A-A\). Consider all ordered pairs of two-element sums whose difference equals \(t\), formed from either the color pair 12, 13, or 23, with the same color pair used on both sides. In each individual record the four underlying vertices are mutually distinct: equality in one color would make \(t\) a single difference. **The two positive-side vertices of one record are disjoint from the two positive-side vertices of every other record**, even across different color pairs. To see this, subtract the equations of two such records having a common positive vertex and cancel that term; B₃ identifies the remaining two three-term multisets. Opposite sides of each individual record are already disjoint. Thus, after that one cancellation, all positive vertices of the first record must cancel positive vertices of the second record, and the same holds on the negative side. The unordered pairs and therefore the color pair coincide, proving the claim. The analogous disjointness holds on the negative side.

If there are \(r\) records, the \(2r\) distinct positive endpoints and the \(2r\) distinct negative endpoints belong to \(Q_1\cup Q_2\cup Q_3\). Equality \(2r=|Q_1\cup Q_2\cup Q_3|\) with \(r>0\) would make both endpoint sets the whole union. Their total sums would be equal, whereas the positive total minus the negative total is \(rt\ne0\). Hence \(r\le\lfloor(3m-1)/2\rfloor\) for \(m\ge1\). The empty case is immediate. For every shared triple vertex, cancelling it gives one of these records; the shared vertex must lie in the remaining color and has at most \(m\) choices. This proves the second bound.

## Integer construction attaining the leading constant

Fix \(L\ge2\). For each color pair \(g\in\{12,13,23\}\) and each \(0\le s<L\), introduce a cell with two vertices, one in each color indexed by \(g\). Work first in the free abelian group with common coordinates \(w,t\), three independent coordinates \(b_g\), and independent private coordinates \(u_{g,s}\). Use
\[
  w+u_{g,s},\qquad w+b_g+s t-u_{g,s}.
\]
The pair sum in cell \((g,s)\) is \(2w+b_g+s t\). Every color has \(m=2L\) vertices.

These vertices form a B₃ set. If two three-term sums agree, each private coordinate forces the multiplicity differences of the two vertices of its cell to equal a common integer \(e_{g,s}\). The common coordinate implies \(\sum e_{g,s}=0\). Any positive unit of \(e_{g,s}\) consumes two slots on the left, so either all these differences vanish or exactly one cell has difference 1 and one cell difference −1. The latter would imply equality of the sums of those two cells after cancelling common terms. Their \(b_g,t\) coordinates identify the cell uniquely. This contradiction proves the assertion. In particular, \(t\) is nonzero and is not a difference of single vertices, as the private-coordinate patterns of different vertices are distinct.

Map the free coordinates to successively larger positive powers of an integer base \(B>6L+6\), with \(t\) at position zero and \(w\) at the highest power. All vertices become positive integers, and \(t\) becomes one. The difference of any two virtual three-term sums has all coordinate magnitudes smaller than \(B\), so successive reduction modulo \(B\) reflects equality. The same argument reflects any proposed single difference equal to \(t\). The construction is thus an ordinary integer B₃ set.

Each adjacent pair of cells \((g,s),(g,s+1)\) yields a positive difference \(t\) of pair sums. There are \(3(L-1)\) such records, each extending to triple sums via any of \(2L\) vertices of the remaining color. The resulting translations are distinct: unique colored representations identify the cells of any fixed color pair, and a triple-sum pair cannot share two vertices since \(t\notin A-A\). Thus
\[
 B(1)\ge6L(L-1)=\tfrac32m^2-3m .
\]
The ratio tends to \(3/2\). The diameter of this construction is allowed to grow freely.
