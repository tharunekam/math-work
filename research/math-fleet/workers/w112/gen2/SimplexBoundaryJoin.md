# A simplex-boundary join realizes an actual unit minor

Let \(K\) be a finite simplicial complex of dimension at least one, with \(f>0\) top facets of size \(k\). Use its integer oriented top boundary \(M\). The following are equivalent:

1. \(M\) has full column rank modulo every prime.
2. For some \(t\ge2\), the physical top boundary of \(K*\partial\Delta^{t-1}\) has a full-column minor of absolute determinant one.
3. The preceding conclusion holds for every sufficiently large \(t\).

This operation changes the dimension and the ground set. The theorem answers the stabilized determinant question. It supplies no descent implication to a unit in \(M\). In particular an integral-acyclic \(K\) acquires a spanning integral tree one degree below the top in every sufficiently large such join. Here is an effective bound in terms of the original matrix alone.

## What the join supplies

New top facets consist of an old facet \(F\) and all but one of the \(t\) new vertices. Write the omitted vertex as its layer \(i\). At a fixed \(F\), the ridge missing two new vertices \(i,j\) gives the difference of its two layer slots, after choosing the coherent boundary orientations of the simplex on the new vertices. Every pair \(i,j\) occurs. Each original ridge \(g\) produces one row in each layer \(i\), with its original signed incidences exactly in that layer, up to an overall row sign. These are all top-boundary rows. Consequently an old mod-\(p\) kernel vector repeats across layers to give a nonzero new kernel vector. This proves necessity.

## Signed row allocation

Suppose \(M\) has full column rank over every prime. Its rows generate \(\mathbb Z^f\) by Smith normal form. For each \(j\) express \(e_j\) as an integral combination of its rows, and expand coefficients into signed copies. The following allocation also applies to any signed-unit array (entries \(0,\pm1\)) whose rows generate its whole coordinate group. It uses the signed allocation from [SubdivisionUnitMinor.md](SubdivisionUnitMinor.md). Here complete graphs of actual two-layer ridges implement all the connections algebraically in every dimension.

Within expression \(j\), pair positive with negative occurrences separately at each old column \(F\), leaving just one unmatched positive occurrence at \(F=j\). Make a graph on its row copies with these pairs as edges. Keep the connected component of the unmatched occurrence. Each discarded component had zero total vector, since its occurrences pair internally. Choose a spanning tree of the retained component. For every tree edge of color \(F\), assign the two incident occurrences in column \(F\) to their own private group; the remaining occurrences at \(F\) across every expression form its principal group. Each principal group is nonempty because of the unmatched occurrence in expression \(F\).

Let \(L\) be the total retained row count. Use at least \(L\) layers, giving each retained copy its own layer. A row in \(M\) has at most one occurrence of each \(F\), so a layer assigns at most once to any given column slot. Assign unused slots to the principal group of their \(F\). Within each group of slots of a fixed \(F\), choose all physical difference rows of a spanning star. Eliminating these unit tree rows identifies exactly the slots of that group. If \(t>L\), the extra principal slots are handled by the same construction.

Along with the chosen differences retain just the \(L\) original ridge copies in the assigned layers. There are \(L-f\) private groups (one tree edge for each of \(L-f\) edges) and \(f\) principal groups. Hence there are \(L\) remaining columns and rows. Each private column is a signed difference on the two row copies joined by its tree edge. Quotient these differences; the quotient coordinates are the sums in each expression. The principal columns become the identity in this quotient, since the signed sum of expression \(j\) is \(e_j\) and the private signs cancel. Thus the original selected square of order \(tf\) has determinant \(\pm1\). This proves sufficiency using literal rows throughout.

## An a priori layer bound

Set \(H=\lfloor k^{f/2}\rfloor\), \(C=\lfloor k^{(f-1)/2}\rfloor\). Hadamard's inequality bounds the absolute maximal minors by \(H\) and their cofactors by \(C\). The nonzero minors have gcd one. There is a Bézout expression for one whose sum of absolute coefficients is at most \(2H\). Indeed choose a positive absolute minor \(d\). If \(d=1\) this is immediate. Otherwise the residues of the signed minors generate \(\mathbb Z/d\). A shortest path from zero to one in their Cayley graph uses at most \(d-1\) steps. Its integer sum has absolute value at most \((d-1)H\), so adding at most \(H\) signed copies of \(d\) adjusts it to one. For each \(f\)-square, the adjugate writes its determinant times each \(e_j\) as an integral row combination with sum of absolute coefficients at most \(fC\). Combine with the Bézout expression for each \(j\). Before discarding components we have at most \(2Hf^2C\) signed copies in total. Thus any \(t\ge\max(2,2Hf^2C)\) suffices, though a short actual integer right inverse usually gives a much smaller value.

The [integer replay](simplex_join_minor.py) constructs a literal square from a supplied right inverse and evaluates it by fraction-free elimination. For a signed \(5\)-by-\(4\) array with complete maximal-minor list \(6,4,3,5,7\), a 31-layer square of order 124 has determinant one. This first example is an abstract array. For the physical oriented triangles \(012\) and \(123\) the same algorithm constructs an eight-column square of determinant \(-1\) using four layers. [Exact outputs](simplex_join_receipt.txt)
