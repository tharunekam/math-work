# Coherent ranks for synchronized random supports

## Verification status

This is a complete written proof of a sufficient support condition for the descent theorem in `RandomLocalDescent.md`. The ordinal construction and its application below have been checked mathematically. Their Lean formalization is pending. The finite catalogue campaign has its own source-bound checker receipts.

## Coherent ranks give precisely the required synchronization

Let `(S_v)_{v∈V}` be a family of countable subsets of a set `I`. Suppose each support has a finite-to-one map

\[
r_v:S_v\longrightarrow\mathbb N
\]

such that the disagreement set

\[
D_{uv}=\{x\in S_u\cap S_v:r_u(x)\ne r_v(x)\}
\]

is finite for every pair of vertices. Define

\[
F_v(n)=\{x\in S_v:r_v(x)\le n\}.
\]

These sets are finite, increase with `n`, and exhaust `S_v`. For a fixed pair choose `N` at least as large as both ranks of every point of `D_uv`. For `n≥N`, a point of the intersection either has the same two ranks, or belongs to both finite truncations. Consequently

\[
F_u(n)\cap S_v=F_v(n)\cap S_u. \tag{A}
\]

Conversely, suppose increasing finite exhaustions satisfy (A). Define `r_v(x)` as the least stage at which `x` appears. This map is finite-to-one. If (A) holds at every stage `n≥N`, a disagreement point must have both ranks at most `N`. Indeed, if the larger rank exceeded `N`, the stage immediately before that rank would violate (A). The disagreement set is therefore contained in the finite set `F_u(N)∩F_v(N)`. Thus coherent finite-to-one ranks and eventually synchronized finite exhaustions are equivalent.

The same equivalence holds when synchronization and coherence are required only for a specified set of pairs, including pairs with a nonzero edge Boolean value.

## An elementary construction on the first uncountable ordinal

There are maps `e_α:α→ℕ` for every `α<ω₁` satisfying

1. Each `e_α` is finite-to-one.
2. For `α<β<ω₁`, the functions `e_β` and `e_α` disagree at finitely many points of `α`.

Here is a transfinite recursive construction. Take the empty map at zero. At a successor, extend the preceding map and assign any natural value to the new point. This preserves both properties.

At a nonzero limit `λ<ω₁`, choose a strictly increasing sequence

\[
0=\alpha_0<\alpha_1<\cdots<\lambda,
\qquad \sup_n\alpha_n=\lambda.
\]

For `α_n≤x<α_{n+1}`, put

\[
e_\lambda(x)=\max\{n,e_{\alpha_{n+1}}(x)\}.
\]

For any natural `k`, a point with `e_λ(x)≤k` lies in one of the finitely many intervals indexed by `n≤k`. Within such an interval it belongs to the finite set where `e_{α_{n+1}}≤k`. Thus every bounded sublevel set of `e_λ` is finite.

Fix `β<λ` and choose `m` with `β≤α_m`. Only intervals indexed by `n<m` meet `β`. On the intersection of each such interval with `β`, the inductive coherence assumption gives finite disagreement between `e_{α_{n+1}}` and `e_β`, whichever ordinal is smaller. Replacing `e_{α_{n+1}}` by its maximum with `n` changes finitely many values, since its sublevel set below `n` is finite. A finite union of these exceptions proves coherence with `e_β`. This completes the recursion.

Now suppose `|I|≤ℵ₁` and identify `I` with a subset of `ω₁`. Every countable `S_v` is bounded in `ω₁`. Choose `α_v<ω₁` containing it and put `r_v=e_{α_v}|S_v`. The restrictions are finite-to-one and pairwise coherent. The preceding equivalence supplies (A) for every pair, with arbitrary cardinality of the vertex set `V`.

## Incidence components permit arbitrarily large ambient sets

Form the bipartite incidence graph whose two sorts are vertices `v` and used coordinates `x`, with incidence exactly when `x∈S_v`. Suppose each connected component contains at most `ℵ₁` coordinates. Apply the ordinal construction separately in each component. The supports in different components are disjoint, so their synchronization is immediate. This gives coherent ranks for the whole support family, with arbitrary cardinalities of `V` and `I`.

A sufficient condition is that every used coordinate belongs to at most `ℵ₁` supports. Each vertex has countable incidence degree and each coordinate has degree at most `ℵ₁`. The set at any finite graph distance from a fixed point has size at most `ℵ₁`, by induction. A component is the union of countably many such sets, so it has size at most `ℵ₁`.

A fixed countable common root is also permitted. First apply this argument to `S_v\R`, where `R` is the root. Give the coordinates of `R` common distinct even ranks. Give every private coordinate twice its constructed rank plus one. Bounded sublevel sets stay finite, and coherence on the common root is exact. This accommodates a common support for the forcing condition `p`.

## Published extension through every finite successor cardinal

Coherent finite-to-one families are classical. Koszmider proves their existence on all countable subsets of `ω_n` for every finite `n` in his 1993 paper. This gives the support theorem above with `ℵ₁` replaced by any fixed `ℵ_n`, including the incidence-component and coordinate-occurrence versions. A finite support may use any rank function, because all its intersections are finite. [Koszmider, *On coherent families of finite-to-one functions*, Journal of Symbolic Logic 58 (1993), 128–138](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/on-coherent-families-of-finitetoone-functions/83342CC67B3B3432754A04EF6053FBE7)

Todorčević's *Coherent Sequences*, Lemma 2.2, supplies coherent finite-to-one maps on `ω₁`. Theorem 16.26 obtains them on all countable subsets of any set carrying a cofinal Kurepa family, and Corollary 16.27 records the finite-`n` conclusion. A cofinal Kurepa family consists of countable subsets that are cofinal under inclusion, and whose traces on any countable set form a countable family. [Todorčević, §§2 and 16, especially printed pp. 9, 111 and 116](https://www.math.toronto.edu/~stevo/cseq.pdf)

The derivation uses the published family directly. For an infinite countable support `S_v`, choose its corresponding function `f_{S_v}`. Finite supports receive arbitrary maps. Restriction of coherence to any intersection gives a finite disagreement set, and the initial equivalence gives (A). The component proof then applies with the selected cardinal bound. The construction requires a finite cardinal index for this unconditional corollary.

## Comparison with established random-algebra linkedness

Dow and Steprāns prove that the product measure algebra on `2^κ` is a countable union of families with every fixed finite number of members having nonzero meet whenever `κ≤2^{ℵ₀}`. Their convention calls a family `k`-linked when every `k+1` members have nonzero meet. This already supports the earlier global forcing-descent argument in that cardinal range. The support construction gives an explicit local mechanism and also applies to arbitrarily large products whose individual incidence components satisfy the bounds above. [Dow and Steprāns, *The σ-Linkedness of the Measure Algebra*, Canadian Mathematical Bulletin 37 (1994), 42–45](https://doi.org/10.4153/CMB-1994-007-7)

## Consequence for the graph descent criterion

Assume the setup of `RandomLocalDescent.md`. A positive product-random condition `p` forces a K4-free graph on a ground vertex set `V` with no countable triangle-free edge cover. Every edge Boolean value has support in `S_u∪S_v`, and the supports satisfy one of the sufficient conditions proved above. Choose the synchronized exhaustions just constructed.

For each stage use lifted vertices `(v,a)`, where `a` assigns bits on `F_v(n)`, and join compatible pairs when (A) holds and the conditional probability of their edge Boolean value exceeds `5/6`. In any hypothetical four-clique, synchronization ensures that the other two assignments add only coordinates outside each edge event's support. Each of the six conditional probabilities therefore stays above `5/6` after conditioning on the combined assignment. Their six events have positive joint conditional measure by the union bound, contradicting the forced K4 exclusion.

Finite-coordinate approximation detects each actual edge at some stage. The countable join statement is interpreted in the ground probability algebra, so the argument applies pair by pair in the extension. Pullback of any ground countable triangle-free cover along these countably many lifts would cover the forced graph. The ground lifted graph consequently has no such cover.

Thus a random-forcing construction with these local support properties would already yield a ground-model witness for Erdős 595. Producing the requisite graph name remains the unresolved construction step.
