# Shadow blow-ups and loose cycles are geometrically realizable

**Finding.** There is no forbidden *ordinary graph* on anchor points that can
close the triangle-removal reduction merely because each of its edges must be
witnessed by an exact-three unit circle. Every finite graph has such a
realization with distinct private witnesses, even if no unintended qualifying
circle is permitted. This is a proof on paper, not a Lean submission.

## Exact graph-expansion construction

Let G be any finite simple graph. Form a triple system on its vertices and one
new vertex `w_e` per edge; its triples are `{u,v,w_e}` for `e={u,v}`. This triple
system is exactly the set of contact triples of **all** unit circles containing
at least three points of a suitable finite planar set. All coordinates may be
real algebraic, and all three chords on each qualifying circle can be made
strictly shorter than two.

Place the original vertices at distinct rational points `(t_v,0)` with all
`t_v` in an interval of length less than two. For an edge with endpoint
coordinates `a<b`, take the unit circle `S_e` centered at

\[
\left((a+b)/2,\sqrt{1-(b-a)^2/4}\right).
\]

It meets the anchor line in exactly its two endpoints. Thus the selected
circles are distinct, no third anchor is on one, and no unit circle anywhere
contains three anchors.

Choose `w_e` on `S_e` successively. Keep it off every other selected circle,
including future ones, and off the points already chosen. Also avoid the
antipodes of the two anchors on `S_e`. Finally consider every pair of points
already present (all anchors are present from the start). At most two unit
circles pass through such a pair. For every such circle other than `S_e` itself,
exclude its intersection with `S_e`. Only finitely many points are forbidden.
There are infinitely many available algebraic points: translate the standard
rational parametrization of the unit circle by its algebraic center.

At insertion, the only old points on `S_e` are its two endpoints: no third
anchor is on it, and earlier private points were kept off future circles.
Any new qualifying circle must pass through the new point and two old ones;
the exclusions force it to be `S_e`. Future choices cannot add contacts to it.
Induction gives exactly the claimed triple system, without accidental unit
circles, diametral contacts, or identifications. In particular the shadow
induced on anchors is exactly G.

## Consequences for the canonical reduction

- Taking G to be the cycle on ℓ vertices realizes every loose 3-uniform cycle
  of length ℓ≥3, with M=ℓ circles on N=2ℓ points. Distinct edges meet exactly
  at the anchors prescribed by the cycle. A fixed loose cycle is therefore
  not geometrically forbidden.
- Taking `G=K_{t,t,t}` realizes arbitrarily large tripartite blow-ups of a
  **shadow triangle**. Its `t³` cross-part anchor triples are all collinear, so
  none lies on a unit circle, although each of its three pairs is supported.
  Here `N=3t+3t²` and `M=3t²`; `t³` is not a positive fraction of `N³`.
- The linear fan in the non-cocircular alternative can occur at its stated
  *local scale*. Take anchors `a,b,c₁,…,c_t` and edges `ab,acᵢ,bcᵢ`. There are
  `N=3t+3` points and `M=2t+1` qualifying circles. The base `ab` is supported,
  and `t=(N−3)/3` different third vertices satisfy the canonical fan conditions:
  `acᵢ` and `bcᵢ` are supported, and `a,b,cᵢ` are collinear and hence not
  unit-cocircular. Nevertheless M is only linear and every private point has
  degree one. Thus an unbounded, even linear-sized, fan **alone** cannot give a
  geometric contradiction.

The tripartite and fan examples can satisfy the well-spread local chord
conditions as well. Put the three anchor classes in small disjoint intervals
around `0, 4/5, 8/5`, of radius less than `1/20`. Every cross-class chord then has
length strictly between `1/2` and `2`. On each selected circle the arc opposite
the midpoint of the minor arc between its two endpoints has an open neighborhood
of points at distance greater than `1/2` from both endpoints: the midpoint of
that opposite arc has distances greater than `√2` from both. Choose the private
point in this neighborhood, still avoiding the finitely many excluded points.
The construction fits in a translate of `[0,6)²`, since all anchors are in an
interval of length less than two and all selected circle centers lie within one
unit of their midpoints. A rational translation preserves algebraicity.

Upstream `reductions/Erdos104.erdos_104.R1.H1.R2.lean`, at commit
`618a8ba165fb9d0097808c5bf546444d1790f289`, already proves
`shadow_graph_trefoil_forcing`. Its H2 also assumes a quadratically dense
exact-three circle family **and** linear minimum point degree. None of these
examples satisfies both global hypotheses as N grows. The construction locates
the missing information: the same pool of only N points must supply third
contacts for quadratically many supported triples. A graph blow-up that forgets
which witnesses coincide loses this constraint.

## Two different abstract obstructions

Do not confuse a blow-up in the shadow with a complete **hypergraph** blow-up
of one contact triple. A dense exact-three family with pair multiplicity at
most two has a linear subfamily of at least one quarter its size: join two
circles when they share a contact pair. Each circle has three pairs, each shared
with at most one other circle, so the conflict graph has maximum degree three.
A greedy independent set suffices. In this linear subfamily, even a `2×2×2`
complete triple block is impossible because one pair would occur twice.
Density and the pair cap alone therefore cannot force a complete triple block.

More generally, a proposed fixed contact pattern containing `j−2` triples on
at most j vertices for some j≥4 cannot be forced by quadratic density even
with high minimum point degree using only abstract triple-system hypotheses.
Kwan, Sah, Sawhney and Simkin's [Theorem 1.1](https://www.mit.edu/~asah/papers/2201.04554.pdf)
constructs, for every fixed girth bound g and all sufficiently large admissible
N, Steiner triple systems avoiding every such configuration for 4≤j≤g. They
still have `N(N−1)/6` triples, every pair in one triple, and point degree
`(N−1)/2`. This is stronger than the anti-Pasch example in the earlier note.
It does **not** assert those Steiner systems are Euclidean circle systems.

Neither argument rules out all finite geometric obstructions. They rule out
two specific shortcuts: declaring a mere shadow blow-up or loose cycle
non-embeddable, and declaring a fixed locally compact pattern unavoidable from
abstract pair-cap density. A new proof still needs a genuinely geometric
consequence of *globally reused* third witnesses in a dense core.
