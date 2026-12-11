# Interface handoff to session 08fc

The live ledger assigns normalization, mass and final supplier application to
sess-20261211-2258-08fc. This note transfers interfaces and read-only proof ideas;
it is not a competing claim or a new accepted mass proof. Preserve 08fc ownership.

## Available f2f3 bridge

Subtree.lean constructs `DyadicRankF2f3.subtree F nd decreases v hv` on the actual
existing OrdinaryForest. Its vertices are exactly the original list filtered by
`Reached F.vertices [v] F.children`. `subtree_vertices`, `subtree_subset`,
`subtree_nodup`, `subtree_root_mem`, `subtree_roots`, `subtree_children` and
`subtree_vertex_le` expose the needed facts. The final source SHA256 is
f21d64b157b422016ac832a915d45910dba5d127eab643b0e5af4abbc27e1fb4.

ForestRanks.lean provides filter_euler_ratio, filter_euler_cap and
strict_euler_lower. `forest_vertex_gt_scale` derives X<v from the actual global
Euler cap. `forest_descends_of_cap` derives all edges decrease for X=2^L.
For a free forest (valuation identically0), `subtree_cancellation` invokes the
original cancellation theorem and returns v*eulerNum(T)=2^K*T.prod.
`capped_forest_rank F nd L cap v hv` then returns L<K and
2^(2*L+(K-L))<v*(2^L+1), using the internally derived descent proof.
The initial source milestone is strict-compiler verified; refer to the final
independent receipt once committed for the kernel/type/axiom gate.

The ordinary type permits a self-cycle at1. Keep the generic subtree's descent
premise explicit. The actual strict Euler cap implies every vertex>2^L≥1 and
therefore discharges it, even when L=0.

## Read-only numerical telescope ideas

For paired rows(v,h), write A=product(v+1), B=product(v), and
M=sum(2^(H-h)). These ideas have not been formalized by f2f3.

An all-list upper lemma can avoid subtraction and positivity assumptions:
if each row's weight c satisfies c*v≤C, then

    (M+C)*B ≤ C*A.

Induct on rows. For the tail, B_t≤A_t, and
(c+M_t+C)*v*B_t ≤ C*B_t+v*C*A_t ≤ C*(v+1)*A_t.
Take C=2^H*2^L. The rank bound h≤H and v≤2^(L+h) supply c*v≤C.
Multiply the strict global cap 2^L*A<(2^L+1)*B by2^H, combine, cancel
B using the resulting strict product inequality, and cancel the common C.
This yields M<2^H, including empty lists. No direct computation of powers is
needed.

For the lower telescope, a recursive suffix predicate may be convenient:

    SuffixBounds L [] := True
    SuffixBounds L ((v,h)::tail) :=
      2^(L+h)*B_tail ≤ (v+1)*A_tail AND SuffixBounds L tail.

With all h≤H, prove 2^(H+L)*(A-B)≤M*A by induction. Use

    A-B = (v+1)*(A_tail-B_tail)+B_tail.

The induction hypothesis handles the first term. Multiply the head suffix
inequality by2^(H-h) to handle the second. Positivity of vertices is unnecessary
for this numerical lemma. The actual sorted-forest adapter must establish the
suffix predicate from the constructed subtree and the real subset Euler ratio;
that implication remains 08fc's proof obligation, not an assumed mass conclusion.

Let X=2^L and E=2^(H-L). An Euler wall

    (X-1)*A ≤ X^2*(A-B)

then gives the weak mass threshold: E*(X-1)=2^H-E and E*X^2=2^(H+L).
The strict wall yields the strict threshold. A is always positive, so its
cancellation is justified.

Under the exact normalization

    (X^q+1)*A = (X+1)*X^(q-1)*B,

X>1,q≥3 and positive A,B, the Euler wall is equivalent to
(X^2-X+1)*A≥X^2*B. Multiplication by the positive normalization factor and
(X^2-X+1)*(X+1)=X^3+1 reduces it to X^2≤X^(q-1). The wall is exact atq=3
and strict atq≥4, which covers the intended odd-prime q≥5 case. The actual
normalization is separately owned by08fc and is not asserted as already proved.
