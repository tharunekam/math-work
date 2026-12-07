# A countable triangle-free cover with unavoidable large colour classes

**Finite deletions.** For every infinite cardinal \(\lambda\) there is a \(K_4\)-free graph \(G\) on exactly \(\lambda\) vertices with a countable triangle-free edge cover such that deleting the edges of any finite family of triangle-free subgraphs leaves vertex chromatic number \(\lambda\).

**Sharp consequence for countable covers.** There exists a countably triangle-free-coverable \(K_4\)-free graph \(G\) of size \(\lambda\) in which *every* countable triangle-free edge cover has infinitely many layers of vertex chromatic number \(\lambda\) if and only if
\[
  (\forall (\kappa_n)_{n<\omega})\quad
  [(\forall n)\ \kappa_n<\lambda]\ \Longrightarrow\
           \prod_{n<\omega}\kappa_n<\lambda .
\]
For example, this holds at \(\lambda=(2^{\aleph_0})^+\), since all smaller cardinals are at most the continuum and its countable power is the continuum. Overlaps between layers are allowed throughout.

## Construction at the stated cardinality

For each positive integer \(r\), take a finite \(K_4\)-free edge-Folkman graph \(F_r\) such that every \(r\)-colouring of its edges has a monochromatic triangle. Existence for every finite \(r\) is the multicolour theorem of Nešetřil and Rödl. [Discussion of the multicolour edge theorem and its reference](https://www.cs.rit.edu/~spr/PUBL/J4.pdf#page=6)

Komjáth's Theorem 16 gives a graph \(Y_r\) of size \(\lambda\), of the same clique number as \(F_r\), such that every vertex colouring with fewer than \(\lambda\) colours contains an induced monochromatic \(F_r\). We use the actual graphs in his proof. At infinite successor cardinals these have finite increasing tuples as vertices; an edge is specified by one of finitely many positive integer differences \(d\) and the corresponding interlacing pattern \(R^d\), oriented by the first coordinate. The edges of any one difference are triangle-free. In a triangle listed by increasing first coordinates, Lemma 9 makes the third difference the sum of the first two or that sum plus one. Three copies of the same positive integer cannot satisfy this. The construction at uncountable limits is a disjoint union of successor constructions, and the case \(\lambda=\aleph_0\) uses finite examples. In all cases the \(Y_r\) can therefore be chosen with countable triangle-free covers. [Komjáth, *Constructions of infinite graphs with Ramsey property*, §3, Lemma 9 and Theorem 16](https://doi.org/10.1002/jgt.22539)

Let \(G\) be the disjoint union of the \(Y_r\). It has \(\lambda\) vertices. Cover each component and union corresponding natural-number layers over the disjoint components, giving a countable triangle-free edge cover. Let \(T_1,\ldots,T_r\) be any finite family of triangle-free subgraphs, also allowing repetitions or empty graphs. If the remaining graph had a proper vertex colouring with \(\gamma<\lambda\) colours, \(Y_r\) would have a monochromatic induced \(F_r\). Every edge of this copy would have to lie in some \(T_i\), contrary to the edge-Folkman property. Indeed assign to each such edge any index of a covering \(T_i\). The case of no deletions follows by deleting a single empty graph. Since the vertex set has size \(\lambda\), the remaining chromatic number is exactly \(\lambda\).

## Counting the layers that reach full chromatic number

Assume the displayed product bound, and fix any countable cover by triangle-free subgraphs \(H_n\). If only finitely many had full vertex chromatic number, delete those finitely many edge sets. Give each remaining \(H_n\) a proper vertex colouring with \(\kappa_n<\lambda\) colours. The tuple of these colours is proper on every residual edge because the edge belongs to some remaining layer. The product bound puts the residual chromatic number below \(\lambda\), contradicting the finite-deletion theorem.

Conversely, suppose \(\lambda\le\prod_n\kappa_n\) for some \(\kappa_n<\lambda\), and let \(G\) be *any* graph of size \(\lambda\) with a countable triangle-free cover \(H_m\). Assign its vertices distinct tags in the product. For each \(m,n\), retain the edges of \(H_m\) whose endpoints have different \(n\)-th coordinates. The retained graph remains triangle-free and has a proper vertex colouring by the \(n\)-th coordinate, of size at most \(\kappa_n\). These countably many graphs cover \(G\), since distinct vertex tags differ somewhere. The construction allows overlapping covers; choosing the first separating coordinate also works. This proves necessity, including for singular cardinals.

This supplies a ZFC family with arbitrarily demanding countable covers. Each example still has a countable triangle-free cover, so it provides no witness to the original Erdős 595.

## Formal scope

`W868.FullChromaticLayers.sharp_threshold` verifies the exact equivalence on a graph satisfying the finite-deletion conclusion and the registered countable-cover predicate. `resistant_of_ramsey` proves the finite-deletion step from the stated vertex- and edge-Ramsey inputs. `refine_by_tags` applies to every countably coverable graph. The ordinary source is `FullChromaticLayers.lean` in the worker experiments. All five declarations passed the supplemental Lean 4.37.0-rc2 checker. The exact read-back input and axiom reports are `full-layers-input.lean` and `full-layers-supplemental.json`. The two published existence theorems above remain external mathematical inputs to the construction.
