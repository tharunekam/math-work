# Rainbow four-sum rigidity without repeated sites, and the general B_h statement

Let A be ordinary B_h, h≥2. Take m pairwise disjoint nonempty colors A₁,…,Aₘ with 2≤m≤h+1 and positive multiplicities r₁,…,rₘ summing to h+1. Impose only equalities between two sums of exactly this common prescribed composition. If all color sizes are comparable to n and the mixed sumset has size O(n^h), their universal abelian group satisfies the same bounded-rank and common-progression conclusions as in CrossBlockCommonProgression.md with volume O(n^h). Constants may depend on h, color proportions and the implied size bound.

In particular take h=3 and four colors with one site each. Every nontrivial allowed equality involves **eight distinct integer sites**. The two quadruples cannot share any color's vertex: cancellation would give equality of two triples, and B₃ would identify all their entries. Arbitrary four positive-frequency colors in a cubic counterexample therefore generate a finitely generated universal abelian group from this restricted set of eight-site integer collisions alone. Real deformations preserving just those equalities have bounded distance from a linear function of the physical integer.

## Finite proof for a prescribed composition

Work in the universal group on vertex symbols modulo the prescribed relations. The true h-sum counts survive in this group because physical evaluation factors through it. The group and its torsion-free quotient each have exactly the original prescribed mixed (h+1)-sum cardinality M, by the same two-way argument as in CrossBlockFourRelationRank.md.

Write S_i for the h-fold mixed sumset obtained by omitting one slot of color i. Its cardinality s_i is exactly the product, over colors j, of the numbers of multisets of the specified residual sizes from A_j; this is comparable to n^h. Let K_i=M/s_i. Then |S_i+A_i|=M. A minimal-growth set X_i⊆S_i for increment A_i has |X_i+t A_i|≤K_i^t |X_i| for all t. Since |h A_i|=binom(|A_i|+h−1,h)≍n^h, one obtains both |X_i|≫n^h and |X_i+h A_i|≪n^h.

For any j≠i, S_i still contains a slot of color j. Lift X_i to the ordered h-tuples of its original representation type and fix all slots but that one by averaging. There are O(n^(h−1)) possible fixed tuples. The remaining permitted A_j values form a set T⊆A_j of size ≫n with a translate contained in X_i. In particular |h A_i+T|≪n^h.

The mixed Petridis/Ruzsa estimates from CrossBlockCommonProgression.md give |h A_i−h A_i|≪n^h, and hence |h A_i+hT|≪n^h by applying the bound |U+tV|≤|U−U|(|U+V|/|U|)^t to U=h A_i, V=T. Finally |hT|≍n^h by B_h and |h A_j−hT|≤|h A_j−h A_j|≪n^h. The triangle inequality through −hT gives |h A_i+h A_j|≪n^h. The pure 2h-fold sums satisfy the same upper bound by growth under S_i.

Choose one fixed anchor in each color and translate independently. The union of the translated pure h-sumsets has size comparable to n^h and bounded doubling, since all its pairwise sums just received the requisite bound. Green–Ruzsa now gives a common proper coset progression of bounded rank and volume O(n^h) containing all normalized vertex sets. A direct rational dimension estimate also follows from X=h A_i, Y={h a:a∈A_i} in Matolcsi–Ruzsa and |2h A_i|≤K_i^(2h) s_i.

## Infinite proof

Assume the infinite B_h row has enumeration a_i≤D i^h and all chosen disjoint colors have positive lower rank density; they need not exhaust A. Use only their union. Project the progressions for its successive full-row prefixes into the infinite presentation. With fixed choices of the color anchors, each fixed iterated sum and difference of this union has O(n^h) prefix growth, whereas a pure h-sumset of one color has ≫n^h distinct labels under physical evaluation. Disjoint translates of that set give finite horizontal fibres for all fixed-order sums and differences, as in InfiniteMixedFourDeformations.md. The pure h-sumset has positive lower physical density. Its signed difference set plus a finite set covers the integers. Selecting lifts of this covering gives an approximate additive map on ℤ with a finite defect set. The same finite-generation and homogenization proofs apply verbatim with h in place of three.

For any fixed selection of colors this yields one finite integral determining set of vertices and one bounded-width real tube for all the universal labels. The result uses actual integer (h+1)-sum relations of the prescribed composition. The existence of an infinite positive-lower-critical-density ordinary B₃ row remains open.
