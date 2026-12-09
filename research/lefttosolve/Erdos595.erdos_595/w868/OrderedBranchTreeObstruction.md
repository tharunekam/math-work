# Countable-diagram graphs on ordered branch trees

Written ZFC supporting theorem, 2026-12-09 UTC. This extends the full diagram-invariant tuple obstruction to ordered trees with dependent, variable branching and genuinely additional prefix relations. It is not a proof of Erdős 595. No Lean check or independent review has yet been performed.

## 1. Statement

Let T be a rooted tree of height omega in the sense that every node has a finite depth, with a unique parent at positive depths. Linearly order the immediate children of each node. The prefix of a branch at depth d is its node at that depth, and the level-d nodes are linearly ordered lexicographically: compare the first different children on their finite root paths. Use the **full space of infinite branches**, so every coherent choice of nodes, one per depth, is a branch.

For each depth d fix one of the following modes, common to all nodes at that depth:

* W: the children of each node form an uncountable well-order.
* R: the children of each node form the reverse of an uncountable well-order.
* Q: each child order contains a copy of the rational order.
* S: all child orders are equipped with order isomorphisms to one fixed nonempty ordered set J_d of cardinality at most the continuum. No well-foundedness or completeness of J_d is required.

In W, R, and Q the branching cardinalities and exact orders may vary arbitrarily between nodes of the same depth. No identification of the child sets at different parents is assumed. The tree may have arbitrarily large cardinality.

Take at most continuum many vertex tags. Each tag specifies a finite or countably infinite tuple length and a collection of permitted complete singleton diagrams. A diagram records, for every depth and every pair of named coordinates, the comparison (<, =, >) of their prefixes at that depth; it therefore includes prefix equality. For a pair of tuples include all comparisons within and between the two tuples, at every depth. In mode S one may also record the actual J_d labels of the next steps, at every named coordinate. The domain consists of **all** tagged injective tuples of infinite branches with permitted singleton diagrams. Adjacency of distinct vertices is any symmetric rule depending only on their tags and the complete ordered pair diagram. The rule may be arbitrary, with no finite positive certificate or definability hypothesis.

**Theorem.** For any fixed finite r >= 4, if this graph is K_r-free then it has a countable edge colouring with no monochromatic triangle. In particular no such K4-free graph is a witness to Erdős 595.

The theorem includes, for example, trees whose branching cardinal at a node depends on its entire path, and trees with countably many small labelled and rich levels interspersed. It is not limited to independently chosen factors in a Cartesian product.

## 2. Tags and finite tests

Refine a vertex tag to include, for every named coordinate and every S-depth d, the J_d label of the branch's child step from depth d to d+1. There are still at most continuum many refined tags: the number of coordinate-depth pairs is countable, each label set has size at most continuum, and continuum raised to the countable power is continuum. The refined tag still specifies the original tuple length. It is harmless if the original adjacency rule did not use the S-labels. The domain with a specified refined tag remains full subject to its permitted singleton diagrams and prescribed labels.

Use disjoint palettes for different-refined-tag edges and same-refined-tag edges. Inject the refined tags into binary sequences. For a different-tag edge use the first bit at which the two codes differ. A triangle cannot have all three edges of this palette with a common colour: that would require three pairwise different bits.

Fix an arbitrary total order on the graph vertices, and orient each same-tag edge forward. Write tau for the full ordered pair diagram of its endpoints. At finite test n retain the first n coordinates (or all if shorter), the prefix comparisons at depths 0,...,n, and the prescribed S-labels for those coordinates and steps with d<n. Say this test is three-replicable if there are three ordered slots of n-prefix tuple configurations in the actual tree, all respecting the same refined tag's prescribed S-labels in the finite test, with the comparison diagram tau_n on each of the three forward pairs. Here a configuration consists of nodes at depth n for the selected coordinates, together with their ancestors. It need not extend to a vertex with the original permitted singleton diagram, and its coordinate nodes need not be distinct. Replication is a finite-diagram condition relative to the actual tree and the particular tag. In the eventual edge colour we will record only n, the prefix length and the finite comparison table, not the actual S-labels or the tag.

If all tests of an edge are three-replicable, the two endpoint singleton comparison diagrams agree: at every finite test the middle slot is simultaneously the left and the right member of a forward pair. This also holds for the full countable diagrams. Denote this common singleton comparison diagram by sigma.

## 3. Amalgamate any fixed finite number of slots

Suppose tau is a same-tag edge diagram with every finite test three-replicable. Fix r finite. For each level d use the named set of coordinates (s,i), where s<r is the slot and i ranges over the fixed coordinate length. Prescribe the comparison of their level-d prefix nodes by sigma within a slot and by tau between distinct slots in increasing slot order, reversing the comparison when the arguments are reversed. Give each name the prescribed S-label at each S-depth from the common refined tag.

For any set of at most three names, and any finite collection of levels and steps, these comparisons and labels are jointly realized in T. Indeed the names meet at most three slots; map their occupied slots increasingly into three slots of a replication of tau_n, taking n greater than all used coordinate indices and levels. The comparison rule and the common refined tag give precisely the prescribed finite data. This assertion does not say that arbitrary four-name diagrams occur in T yet.

At every depth the equality comparisons define an equivalence relation on the names; the strict comparisons define a strict total order on the quotient. All equality compatibility, trichotomy and transitivity conditions follow from the preceding tests on at most three names. Equality at level d+1 implies equality at d, and distinct parent classes keep their relative order at level d+1, by the two-name tests. At level zero all names are equivalent. Thus the quotient classes form an abstract ordered tree of finite levels with parent maps given by restriction. This countable tree is the union of the named paths, with no extraneous nodes. The prescribed order on the children of a class is the restriction of the level order, and the level order is recovered lexicographically from those child orders.

Consider the children of any fixed parent class P at depth d in the abstract tree. Each slot separately contributes a set of children linearly ordered exactly like a subset of the children of one actual node of T: restrict to those coordinates of the slot whose depth-d prefix belongs to P and use the singleton diagram of the actual original endpoint. Therefore:

* In W mode each of these r sets is well-ordered. Their finite union is well-ordered: for a nonempty subset take the least among the finitely many minima of its intersections with the sets. The union is countable and so its order type is a countable ordinal. It embeds into the children of **every** actual node at depth d.
* In R mode reverse all comparisons and use the same argument.
* In Q mode any countable linear order embeds into Q: enumerate its elements, recursively placing each new element between the finitely many already placed lower and upper bounds. It consequently embeds into every actual child order at this depth.
* In S mode each abstract child class has a unique label in J_d. This is well-defined because any two names with the same depth-(d+1) prefix also have the same depth-d parent, and the two-name realization gives the same label. Two distinct children of P have different labels (same label at the same actual parent would mean the same child), and their ordering agrees with the ordering of their labels, again by two-name realization. Hence the prescribed map into J_d is an order embedding, with the exact required labels.

Construct an embedding of the abstract tree into T by recursion on depth. Map the unique root to the root. For every parent class at the current level map its children into the children of its already assigned image using the embedding just obtained for the relevant mode. Separate parents have disjoint child sets, so each level map is injective and preserves all comparisons. The maps respect parents and in S-mode preserve labels. Countably many levels and countably many classes cause no choice or cardinality issue in ZFC. The image of each named path is an infinite coherent branch of T, since the branch domain is full.

Read the reconstructed branch tuples in each of the r slots. Each has the original singleton diagram and refined tag and is injective: any distinct coordinate branches of the original tuple differ at some finite prefix, and that inequality is retained. Each forward pair has the full diagram tau, including all prescribed labels. The reconstructed vertices are distinct: the same-tag original edge had distinct endpoints, so there is a coordinate with a differing finite prefix between them; this inequality holds on every forward pair. By full domain membership and adjacency invariance all r vertices are present and form a K_r. This contradicts the hypothesis.

We have proved that every same-tag edge has some non-three-replicable finite test, even though the full adjacency rule need not be locally decided.

## 4. Countable palette

For each forward same-refined-tag edge choose its least failing test n. Colour it by (n, actual prefix length, comparison table tau_n), with a separate palette marker. There are only countably many such finite comparison tables across all n. In particular the possibly continuum-sized S-labels are not stored in this colour.

Suppose three vertices in increasing order form a monochromatic triangle using this palette. They have one common refined tag, their three forward pairs have the same test table, and the same n. Their actual depth-n prefix configurations respect that tag's prescribed finite S-labels. They are exactly a three-replication of the common finite test, contradicting the choice of n for each edge. Together with the different-tag binary split, this proves the theorem. Taking the colour classes as spanning triangle-free subgraphs gives the exact countable-cover notion in the registered Erdős 595 statement.

## 5. Additional structure and boundaries

This is more than the earlier theorem for complete order types of tuples over a single linear order. For example take the full branch space of an infinitely high tree with uncountable well-ordered children at each node. Take as vertices all pairs (a,b) of branches with the root-child of a strictly before that of b. Join (a,b) to (c,d) when the root-child of b equals the root-child of c, or the root-child of d equals the root-child of a. This graph projects by a graph homomorphism onto the two-coordinate shift graph of root-child indices. That shift graph is triangle-free: adjacent pairs have different first indices, and for increasing first indices of a purported triangle the second index of its least pair must equal both other first indices. Thus the branch graph is triangle-free.

Yet adjacency is not determined by the full linear order type of the four infinite branches in their lexicographic order. Choose four branches a<b<c<d with b,c sharing a root-child, and with a and d in earlier and later root-children respectively. This is possible by nontrivial branching below that child. The two vertices are adjacent. Now choose a'<b'<c'<d' in four distinct root-children. They have the identical full linear order type, but the corresponding two vertices are nonadjacent. The prefix relations are genuinely additional information. The preceding proof handles arbitrary countably many such relations across all depths, not just this elementary shift graph.

The full branch and full diagram domain assumptions are substantive. At the embedding step one cannot silently assert that a reconstructed infinite path lies in an arbitrary chosen subset of branches or that a reconstructed tuple survives an extra selection rule. The fixed per-level modes are also substantive: the proof does not allow a small child order at one parent to be used in place of an arbitrary rich child order, or assume that arbitrary node-dependent mixtures of orientations preserve realizability. The permitted S-labels use specified common order identifications at their level. With arbitrary countable tuple subfamilies, finite positive adjacency certificates still give separate sufficient cover criteria, but the present theorem does not treat the unrestricted case.

This rules out dependent ordered-tree template constructions with full branches and the stated branching richness, including arbitrary infinitary rules over all prefix comparisons, as a ZFC witness. It supplies no construction defeating every colouring of a single K4-free graph. The original positive existence remains open. Written proof only; independent review and Lean formalization are outstanding.
