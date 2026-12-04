# Exact singleton gate and strict binary amplification

2026-12-04. Continuation of ShortDeficiency.md, with a separate noncopy maximum-order Paley17 example. All statements here are written/computational, not a new kernel verdict or solution of the parent.

## 1. Truncation commutes with full-core peeling at the level of feasible endpoint covers

Let P0=(E x W) minus L, Q its full recurrent two-color rectangle core. Fix any endpoint set Z covering L. For ANY subfamily of the original clauses, the residual formula on P0 minus the pairs covered by Z is satisfiable iff that subfamily restricted to Q minus those pairs is satisfiable.

Necessity follows by restriction. For sufficiency, take a satisfying paint on residual Q and extend it arbitrarily to all Q; extend from Q to P0 by the first-removal paint of (47). Any original clause of the chosen subfamily avoiding Z that is monochromatic under this extension must lie wholly in Q by (47), hence wholly in residual Q, a contradiction. This does not require choosing a new core after each endpoint cover. In particular, the endpoint optimizations gamma_r(L) on raw and fully peeled formulas are identical for every truncation r.

## 2. The exact singleton matching identity

For k>=2, an interface singleton {p} of color c is an original candidate clause precisely when the two endpoints of p have a common retained c-clique of size k-2. There are no additional internal-side edge tests on singleton sides. The singleton system is satisfiable after covering L and endpoints Z iff every pair with both singleton colors is covered by Z. Indeed an uncovered pair with both colors prohibits both paint choices; at any other pair independently choose a permitted color. Hence by bipartite Konig,

    gamma_1(L) = nu(L union D_(k-2)).

Together with monotonicity of gamma_r and (69), this gives

    nu(L union D_(k-2)) <= gamma_short(L) <= nu(L union D_(k-3)).   (72)

Here k>=3 and D_q is the dual common retained q-clique relation. This is an exact one-clique-size sandwich. A bound on the smaller D_(k-2) matching is not sufficient for an upper bound on gamma_short.

## 3. Exact example showing binary amplification

Use a different noncopy Paley17 replacement with nine deleted and nine new vertices:

    E = [0,4,6,7,8,9,11,13,14]
    U = [1,2,3,5,10,12,15,16]
    T = [0,1,9,8,2,11,14,13]
    W = [3,4,5,6,7,10,12,15,16].

As before, T is the ordered retained embedding in another Paley17 copy, with all prescribed colors agreeing. Both graphs have maximum avoiding order. The verified exact radius-one matching is 6, so this is not an identical-copy case. For L empty, the dual singleton relation has matching size 6, hence gamma_1=6. The companion exact script generates all 504 short candidate clauses (246 blue, 258 red), enumerates all C(18,8)=43758 endpoint sets of cardinality 8, and uses the exact opposite-path criterion of (68) to test the residual short formula. There are 42975 covers rejected by a surviving dual singleton and 783 that cover all such singleton pairs but are rejected by a binary-containing contradiction. None is feasible. If a cover of cardinality less than 8 were feasible, extending it to cardinality 8 would remain feasible, so none exists. Cover all nine old endpoints to attain cost nine. Therefore

    gamma_1(empty)=6 < gamma_short(empty)=9 = gamma_full(empty).   (73)

The proof of Section 1 establishes that the raw enumeration measures exactly the recurrent-core endpoint optimization, not merely a different unpeeled quantity.

This example and (71) establish both possible strict gaps of the truncation hierarchy on actual noncopy maximum-order replacements. The earlier identical-copy data did not distinguish them. No separated-scale claim follows. The next problem is to control the matching upper gate D_(k-3) or derive a quantitative structure theorem for the binary contradictions that lift a singleton deficit. No independent subagent was available; the earlier pinned ShortDeficiency check is still running and has not certified the new draft.
