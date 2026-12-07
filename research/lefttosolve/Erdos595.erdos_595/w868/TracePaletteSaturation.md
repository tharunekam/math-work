# Exact extension of bipartite edge precolourings and simultaneous palette saturation

**W868 / Erdős 595.** Let μ be an infinite cardinal. A μ-colouring of the edges of a simple graph is *admissible* if none of its triangles is monochromatic; equivalently the graph is a union of at most μ triangle-free edge layers. The palette is the fixed set μ: extending a precolouring below means preserving its actual values, without renumbering them.

## 1. Sharp universal extension criterion

For a bipartite graph M the following are equivalent.

1. M contains no $K_{2,\mu}$ as a subgraph: each pair of distinct vertices belonging to the same part of a bipartition has fewer than μ common M-neighbours.
2. For every μ-admissibly colourable graph G containing M, every assignment $d:E(M)\to\mu$ extends to an admissible colouring of G.
3. The extension assertion in (2) holds just for $K_4$-free, μ-admissibly colourable G that have the same vertices as M.

**Proof of 1 ⇒ 2.** Extend a bipartition of M to V(G), putting any additional vertices on either side. Fix an admissible old colouring $c:E(G)\to\mu$. Reserve one value 0 and partition $\mu\setminus\{0\}$ into disjoint sets $P_j$, $j<\mu$, each of cardinality μ. Retain d on all marked edges E(M). Give every other edge crossing the bipartition colour 0. For a same-side edge xy of old colour j choose a new colour in $P_j$, excluding
\[
  B_{xy}=\{d(xz):xz,yz\in E(M),\ d(xz)=d(yz)\}.
\]
There are fewer than μ excluded values, even when μ is singular. The zero layer is bipartite. A positive monochromatic triangle on one side would lie inside a single old layer, because its three colours belong to the same $P_j$. A positive monochromatic triangle meeting both sides must have two marked crossing edges, and their common colour was excluded on its third edge. This proves extension. The proof in fact needs the bound on $B_{xy}$ only for the same-side pairs xy that belong to E(G); other pairs cannot close a triangle. More precisely, for the chosen partition of the palette it suffices that $P_{c(xy)}$ is not contained in $B_{xy}$.

The implication 2 ⇒ 3 is immediate. For **3 ⇒ 1**, suppose a,b have distinct common M-neighbours $z_\xi$ for $\xi<\mu$. They are on the same side. Let G be M with just the one extra edge ab. This G is $K_4$-free: M is bipartite, and creating a $K_4$ would require at least two former same-side nonedges. Two triangle-free layers, M and $\{ab\}$, cover G. Prescribe $d(az_\xi)=d(bz_\xi)=\xi$, and assign arbitrary values to the remaining marked edges. Any choice ξ for ab completes the monochromatic triangle $a,b,z_\xi$. Thus this single extra edge already prevents extension. ∎

The result applies, in particular, to every exact precolouring of a forest, of any size: two distinct vertices of a forest have at most one common neighbour. The distinction between an externally prescribed colouring and one forced by the graph is essential. The two-hub example has an admissible colouring of its full edge set; only that particular precolouring cannot extend.

## 2. One colouring simultaneously saturates all large prescribed traces

Let κ and μ be infinite cardinals with μ≤κ. Let G admit an admissible μ-colouring, and let $(F_i)_{i\in I}$ be any family of edge sets, with $|I|\le\kappa$ and $|F_i|\ge\kappa$ for every i. There is a single admissible $d:E(G)\to\mu$ such that
\[
  |F_i\cap d^{-1}(\{\xi\})|\ge \kappa
  \quad\text{for every }i\in I,\ \xi<\mu.
\]
In particular if $|F_i|=\kappa$ the multiplicity on that trace is exactly κ. No incidence, independence, disjointness or cofinality assumption on the traces is needed. The graph itself may have arbitrarily many vertices or edges; $K_4$-freeness is unnecessary.

**Proof.** The empty family is immediate. Schedule all triples $(i,\xi,\alpha)\in I\times\mu\times\kappa$ in a sequence of length κ. For a triple at stage $\beta<\kappa$, fewer than κ vertices occur on previously selected edges. Indeed at most $2\cdot|\beta|$ vertices have occurred; for finite β this is finite, and for infinite β its cardinal is $|\beta|<\kappa$. Fewer than κ edges have both endpoints among these vertices (a finite set has finitely many pairs, and an infinite set of cardinal θ has θ pairs). Choose an edge in $F_i$ with at least one endpoint outside the earlier vertices and prescribe it colour ξ. This edge is new. The selected edges form a forest: a hypothetical finite cycle has a last-inserted edge whose two endpoints already appeared on other cycle edges. Apply the forest case of §1 to extend the prescription. Varying α supplies κ distinct marked edges for every $(i,\xi)$. ∎

Thus a countable family of fixed infinite traces can all contain infinitely many edges in every colour of a single admissible countable colouring. More generally an arbitrarily large predetermined menu, with each trace at least as large as the number of traces and the palette, cannot by itself oblige a colour to be absent from some trace. The cardinal estimates are for each individual $\beta<\kappa$; no regularity of κ was used.

## 3. Scope for the anchored strategy

The finite trace argument in [AnchoredInducedRamseyTraces.md](AnchoredInducedRamseyTraces.md) chooses its relevant triangle-free trace after inspecting colours and forces a new colour relative to a finite set of roles. The saturation theorem rules out replacing those roles by the full ranges on the prescribed large traces of §2, assuming the constructed host is countably coverable. It does not rule out a colouring-dependent collection of traces, a cross-trace coherence obligation, or a host which is itself not countably coverable. The sharp counterexample in §1 pinpoints one useful local constraint: prescribing equal colours along the two edges of every two-step path through μ distinct common neighbours can exhaust the palette for one closing edge. For a positive solution to Erdős 595 this agreement must follow from every colouring of a $K_4$-free host; prescribing it is insufficient.

All results in this note are elementary ZFC arguments. This note is a research proof, not a Lean checker receipt or a solution of the original countably-Ramsey existence problem.
