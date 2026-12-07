# Graph Ramsey absoluteness for ordinary Prikry forcing

Let $M$ be a ground model of ZFC with a normal measure on a measurable cardinal $\kappa$, and let $M[a]$ be its ordinary Prikry extension. For every infinite cardinal $\delta$, the following statement has the same truth value in the two models.

> There exists a $K_4$-free graph on $\delta$ vertices such that every countable edge colouring has a monochromatic triangle.

In addition, for each fixed ground graph, countable coverability by triangle-free graphs has the same truth value in the two models. These statements give a restriction on attempts to settle Erdős 595 by forcing. The existence of an unconditional graph in ZFC remains open.

## Reflection of a new graph

Work below a condition $p$ that forces the existence of a witness on $\delta$. By choice fix a name for the edge relation on the ground ordinal $\delta$ and strengthen $p$ if needed. A Prikry condition specifies a finite increasing stem and a permitted measure-one tail. Conditions with the same stem have a common strengthening whenever finitely many are given. Intersect their measure-one tails.

For each finite ground stem $s$, form in $M$ the graph $H_s$ on $\delta$ whose edges are the pairs that some condition below $p$ with exactly stem $s$ forces into the named graph. If four vertices spanned a clique in $H_s$, choose one condition witnessing each of their six edges. A common strengthening would force a four-clique, contradicting $p$. Thus every $H_s$ is $K_4$-free.

In an extension through $p$, each actual edge is forced to occur by a condition in the generic filter below $p$. The stem of that condition is a finite initial segment of the single Prikry sequence $a$. The actual graph is therefore a subgraph of the union of the countably many ground graphs $H_{a\upharpoonright n}$. Each finite stem is itself a ground object, even though the infinite sequence of stems is new.

If all $H_s$ admitted ground countable triangle-free covers, choose one cover for each $s$ in $M$. Such covers still work in $M[a]$. Coverage is an edgewise statement on an unchanged ground set, and any triangle would already be a ground finite witness. In $M[a]$ use the covers at the countably many realised stems and intersect their layers with the actual graph. The resulting countable triangle-free cover contradicts the witness. Some ground $H_s$ already has the Ramsey property on exactly $\delta$ vertices.

This direction uses only six-wise compatibility inside each stem class and the countable list of realised stems. More generally, a forcing may have a ground family of six-linked classes such that a countable subfamily in each generic extension covers a cofinal part of the generic filter. The same argument applies below any condition where those properties hold. The family of all classes can have arbitrary cardinality.

## Preservation of a ground graph

Take a ground graph $G$ and suppose $p$ forces a countable triangle-free cover. Assign to each edge the least index of a layer containing it, so $p$ forces a natural-number edge colouring with no monochromatic triangle. Fix a ground edge $e$. For each $n$, the Prikry property gives a direct extension of $p$ deciding whether the colour of $e$ equals $n$. All these extensions have exactly the stem of $p$. Intersect their countably many measure-one tails. The resulting direct extension decides every such equality, and at least one of them must be true since $p$ forces the colour to be a natural number.

For each ground edge $e$, choose such a direct extension $p_e$ and its decided colour $n_e$ in $M$. If a ground triangle were monochromatic under $e\mapsto n_e$, the three corresponding conditions would have a common strengthening, since they all have the stem of $p$. That strengthening would force a monochromatic triangle. Thus the decided colours define a ground triangle-free cover. In the other direction, any existing ground cover persists in the extension. In particular every ground Ramsey witness on $\delta$ remains one. Prikry forcing preserves cardinals, giving the asserted equality of the sets of witness cardinals. If either set is nonempty, their least members agree.

The forcing facts used here are Prikry’s cardinal preservation theorem and pure decision for a fixed stem. Both appear in A. R. D. Mathias, *On sequences generic in the sense of Prikry*, Theorem 2.1 and Lemma 2.6. [Article and primary source](https://doi.org/10.1017/S1446788700028755)

## Other palettes and the Lean argument

For finite $3\le r<s$, the same proof applies to $K_s$-free graphs and monochromatic $K_r$. Each envelope excludes $K_s$ by combining $\binom{s}{2}$ edge decisions. A prospective monochromatic $K_r$ in a ground colouring contradicts compatibility of its finitely many pure decisions. For every infinite ground palette cardinal $\mu<\kappa$, direct decision uses a $\mu$-fold intersection in the measure, and countably many covers of size $\mu$ have size $\mu$. This gives the same absoluteness at every preserved vertex cardinal for that palette.

The ordinary Lean module `LinkedEnvelopes.lean` formalizes the combinatorial steps for the countable triangle colouring problem. Its lemmas prove clique exclusion from common finite graph extensions, extraction from a countably indexed list of active envelopes, and the cover supplied by pure edge decisions. The model-theoretic application to Prikry forcing is the written argument above.
