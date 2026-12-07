# Descent by colouring the shared residual-support incidence graph

Status: complete written conditional theorem in ZFC; no Lean forcing formalization and no root solution. This is a different criterion from the disjoint and common-monotone residual noise criteria, permitting arbitrary nonmonotone dependence on shared coordinates. It changes no numerical catalogue or hosted compiler files.

## Setting and shared supports

Use the notation of PrivateEdgeNoiseDescent.md. Let p force a K4-free, countably edge-Ramsey graph on a ground set V, in either a Cohen product or a fair-coin product probability algebra on I=J disjoint union L. B_e is the Boolean value of p and the edge assertion for the pair e={u,v}. Write T_e=S_u union S_v for the countable vertex support in J, and suppose B_e is supported on T_e union R_e, with R_e a countable subset of L. The possible graph P has exactly the pairs with B_e nonzero.

For each possible edge e, put

    W_e = union {R_e intersect R_f : f != e and e,f are edges of some K4 in P}.

Thus W_e is countable. Only these shared residual coordinates can make two decisions for edges of one proposed four-clique incompatible. Private remainders R_e minus W_e are pairwise disjoint on every K4 of P and are also disjoint from every other R_f of that K4. Define a graph C on L by making two distinct coordinates adjacent whenever they both belong to some W_e. No restriction is placed on how many edges use one coordinate.

**Theorem (Cohen).** If C has a proper colouring h:L -> 2^N, there is a countable collection of graph names H_m in the J-coordinate subforcing, each forced K4-free, whose edge Boolean values are supported on the corresponding T_e, and whose union contains the original graph below p. At least one H_m is forced countably edge-Ramsey by a nonzero J-condition. Consequently Erdős 595 holds in the ground model, by VertexLocalForcingDescent.md.

This only requires chromatic number of C at most the ground continuum, not a bound on |L|, |J|, |V|, or the size of the union of all residual supports. There is no common orientation hypothesis.

## Countable family of assignments

For each integer k and each map a:2^k -> 2 define the ground total assignment f_(k,a):L -> 2 by f_(k,a)(i)=a(h(i) restricted to k). Enumerate these countably many maps as f_m. Given any finite partial assignment d on W_e, h is injective on dom(d), so some k distinguishes its finitely many h-values. Define a on those distinct prefixes to match d, and arbitrarily on the others. Then d is contained in f_m. The same family works simultaneously for all e. It need not match any arbitrary finite assignment across distinct W_e's; that stronger assertion is not used.

## Cohen proof

For e and m define A_(e,m) in the complete Cohen algebra on T_e to be the join of the cylinder conditions [s restricted T_e] over all finite conditions s on T_e union R_e satisfying

    [s] <= B_e,   s restricted W_e is contained in f_m.

The empty join is zero. An impossible edge has zero value in every layer. Every finite deciding condition s for B_e qualifies for some m by the countable assignment property. Since these deciding conditions are dense below B_e, in the full Boolean algebra

    B_e <= join_m A_(e,m).

Define H_m by the values A_(e,m). Fix m and a quartet with nonzero meet of its six A-values. All six pairs belong to P. In the Cohen algebra on T=union of the four S_v choose a finite cylinder below that meet. Sequentially strengthen this cylinder for the six edges: at each step it has nonzero meet with one of the projected cylinders in the join defining A_(e,m), so choose the corresponding s_e and adjoin its base restriction. After six steps obtain a finite base condition extending all the base restrictions. Any shared residual coordinate of two of the chosen s_e lies in both W_e and W_f and both conditions assign f_m there. Thus all six residual restrictions are compatible, even when the individual R_e are huge or overlap. The union of those restrictions and the final base condition is a finite condition below all six B_e. This forces p and a K4, impossible. Therefore H_m is forced K4-free.

## Ramsey transfer for countably many layers

Let pi_J(p) be the least J-algebra element above p. Suppose no nonzero J-condition below pi_J(p) forces any H_m to resist countable triangle-free covers. By Boolean negation and density, pi_J(p) forces every H_m countably coverable. The forcing theorem and choice yield a sequence of such covers there. These covers, and the K4-freeness assertions, are absolute on passing to the full extension: all relevant edges, triangles and four-cliques are finite tuples from the ground vertex set. In the full extension below p, every edge of the original graph lies in at least one H_m by the Boolean inequality above. Restrict all the covers to the original graph and enumerate the countable double sequence. This is a countable triangle-free cover, contradicting p. Thus some nonzero q in the J-algebra forces one H_m countably Ramsey. Add the countable coordinate support of q to each vertex's support if necessary; then the previous Cohen local decision descent applies, with no size restriction on J.

## Random extension under synchronized residual ranks

In the random case the same conclusion about H_m holds under the additional hypothesis that a global rank r:L -> N is finite-to-one on each W_e. More generally one may take finite exhaustions F_(e,k) of W_e satisfying F_(e,k) intersect W_f = F_(f,k) intersect W_e at every k whenever e,f belong to one possible K4. A global rank gives these by F_(e,k)={i in W_e:r(i)<=k}. Finite W_e need no rank construction: simply take F_(e,k)=W_e. The random local descent into the ground model still requires the earlier synchronization criterion on the vertex supports S_v (or a sigma-6-linked J-algebra).

First project out the private remainders D_e=R_e minus W_e by conditional positivity. On the countable support T_e union W_e set B'_e equal to the event that the conditional probability of B_e, integrating over D_e, is positive. Then B_e <= B'_e modulo null sets by Fubini. Fix a quartet of P. Its six D_e are disjoint from each other and from every T_f and W_f of the quartet, by the definition of W_e. Integrating over the D_e shows that the six B'_e have zero meet: a positive meet would give a positive integral of the product of the six strictly positive conditional marginals, contradicting the zero meet of the B_e. This is the private-block argument, but on edge-specific shared supports rather than a common vertex universe.

For k,m, define A_(e,k,m) on T_e as the event that the conditional probability of B'_e after fixing all bits on F_(e,k) to f_m exceeds 5/6. More explicitly this is the section measure on W_e minus F_(e,k) for the specified base x and finite assignment; choose measurable representatives and work modulo null sets. Define zero for impossible pairs. These events contain every original edge in at least one layer in the Boolean sense. Indeed the conditional expectations of the indicator of B'_e on T_e union F_(e,k) converge in L1 to the indicator of B'_e. Cylinder approximation proves this directly: approximate the indicator in L1 by a function depending on finitely many coordinates, then use contraction of conditional expectation once the residual coordinates are included. If a positive-measure part of B'_e had every conditional expectation at most 5/6, the L1 error would stay bounded below by one sixth of its measure. Hence almost every point in B'_e has some k with conditional probability greater than 5/6. Its finite bit pattern on F_(e,k) matches some f_m. Therefore B_e <= join_(k,m) A_(e,k,m).

Each layer is K4-free. For a proposed quartet all six possible edges have synchronized F_(e,k). Write F for their finite union and T for the four vertex supports' union. Condition on x on T and on f_m restricted to F. For each edge, the remaining fixed bits outside F_(e,k) belong to coordinates not in W_e: if i in W_e and F_(f,k), synchronization would put i in F_(e,k). Consequently the conditional marginal of B'_e equals its probability used in defining A_(e,k,m). If x lies in all six A-values, each marginal exceeds 5/6. The union bound (no independence of the B'_e is required) makes the conditional measure of their intersection strictly positive. A positive-measure set of such x would give positive measure to the sixfold meet of the B'_e, since the specified assignment on finite F itself has positive probability. This is impossible. Thus each A-layer forces K4-freeness. Apply the same countable-layer transfer as in the Cohen case, with pairs (k,m) as the layer index. If needed, add the support of the resulting nonzero J-condition as a common root to the vertex supports using the coherent-support lemma.

## Consequences and scope

1. The criterion permits nonmonotone shared noise. For example, the four-vertex opposite-edge bit example in PrivateEdgeNoiseDescent.md has W_e of size at most one: its unprojected possible graph is K4, but these layers separate the two contradictory bit decisions. Thus the countable envelope is genuinely different from taking a single positivity projection.
2. If each residual coordinate belongs to at most continuum many W_e, its degree in C is at most continuum (each W_e countable). Every connected component of C then has size at most continuum, by enumerating its finite-distance balls; colour each component injectively in 2^N and reuse the labels between components. This permits arbitrarily large L and entirely arbitrary dependence on each countable support.
3. In a ground model with no prize witness, any Cohen-forced witness with countable vertex supports must have a shared-support cooccurrence graph of chromatic number strictly greater than the ground continuum, for every such support decomposition. In particular, sparse residual reuse cannot supply a first witness. In the random case this necessary test applies under the synchronized rank and vertex hypotheses. This is a restricted forcing-name obstruction, not a global negative result, and is consistent with Sh289.
4. A positive route still needs an actual forced graph with the Ramsey property and these hypotheses, or an independent ZFC construction. The two forcing theorems above are complete written arguments only. They do not prove the original root, do not change the finite proof campaign, and do not justify a catalog filing.

Source baseline: e11734123e0c8719dcff7bae022858c109c9559d. Earlier criteria: PrivateEdgeNoiseDescent.md (9da6725d507c9eb73d98fe3a29b31ae412003e23), MonotoneSharedNoiseDescent.md (f64c0b684ac7d75ee896fbedc21acad999c3c210), and the corrected VertexLocalForcingDescent.md. Pinned finite receipt 055231e3b55339e093dd5a63242319196d0efac6 is separate; no compiler processes were launched for this note.
