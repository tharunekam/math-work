# Truncated-rectangle deficiency and a genuine short/full obstruction gap

2026-12-04; written finite mathematics and executed certificate, not a solution of Erdős 77.

## 1. A truncation gate using actual retained common cliques

Continue the endpoint cover model (66)-(68) with deleted set E of size h, replacement W of size t<=h, retained U, and arbitrary near relation L. For integer r>=1, define gamma_r(L) using clauses with at most r interface pairs (so gamma_2=gamma_short). Put q=max(0,k-r-1). For each pair (e,w), let A_c(e,w) mean that its common retained c-neighborhood contains a c-clique of size q (including the empty clique if q=0). Define D_q by simultaneous A_red and A_blue.

Every candidate rectangle D x B with |D||B|<=r has nonempty D,B and |D|+|B|<=|D||B|+1<=r+1; this follows from (|D|-1)(|B|-1)>=0. Its retained clique therefore has at least q vertices, all adjacent in its color to every pair in the rectangle. Thus every variable in that rectangle satisfies A_c. Paint each interface pair red if it does not satisfy A_red, and blue otherwise. Every realized truncated rectangle is blue, and every pair in it belongs to D_q. Equivalently a min vertex cover of L union D_q is a feasible endpoint cover: a residual rectangle cannot be monochromatic under the paint. This proves the finite bound

    gamma_r(L) <= nu(L union D_q).                              (69)

The same bound holds for the truncated recurrent-core system, because dropping clauses cannot increase gamma_r. This is a truncation-specific common-clique matching criterion, not a bound on the full recurrent core or an assertion that all pairs with both cliques are short-contradictory.

More directly, let S subset E have the following deficient-color property: for each e in S one color c_e has no q-clique in its own retained neighborhood. Then D_q has no edge incident to S. Cover E minus S, and use a minimum vertex cover of L restricted to S x W. Paint every remaining row by c_e. Every nonempty truncated rectangle contains a pair on one of these rows; if it is monochromatic it contradicts the deficient-color condition. Hence

    gamma_r(L) <= h-|S|+nu(L restricted to S x W).                 (70)

For h=t this is a strict gap below t whenever L fails Hall on S. In that event (67) forces a genuine long-clause obstruction for every feasible short paint at any minimum short cover. The result applies equally to column deficiencies, with h replaced by t and the other side interchanged. At a given feasible cover, the entire residual full system is unsatisfiable whenever its size is below t, not just the chosen short paint.

## 2. Exact noncopy Paley17 certificate: the gap really occurs

The preceding 1300 identical-copy cases all had gamma_short=t. That is NOT a universal property of actual maximum-order replacements. Use k=4 and the Paley17 coloring (red iff a-b is a nonzero square mod 17). Its order is R(4,4)-1=17 by the classical Greenwood-Gleason result; see https://mathworld.wolfram.com/PaleyGraph.html. Take

    E = [0,1,2,3,6,7,8,10,12,13,16]
    U = [4,5,9,11,14,15]
    T = [0,1,3,7,10,6]
    W = [2,4,5,8,9,11,12,13,14,15,16]

Identify the retained vertices U with the corresponding entries T in another Paley17 copy; the displayed mapping preserves all 15 retained edge colors (checked exactly). W is the complement of T in that copy, with edges and rows inherited from the copy. Both sides are jointly avoiding, not merely individually feasible. The old vertex e=13 is red to every retained vertex; its row is 111111 and no W row equals it. Let L consist of the exact equal-row pairs. It has matching size 4; the radius-one relation has matching size 10, but we do NOT assert the strict short gap for that larger relation.

For r=2, q=1, S={13} satisfies (70) with c_e blue and no incident L edge. Cover all ten other old vertices, leaving exactly the row of e=13 and the eleven new vertices. All short clauses on this rectangle are red, so all-blue paint satisfies them. Consequently

    gamma_short(L) <= 10 < 11 = gamma_full(L).                   (71)

This is a strict certified inequality; the exact minimum gamma_short is not asserted. The same cover works with L empty. Peeling can only remove more clauses. A long witness for the all-blue row is the blue triangle [2,5,8] in W, together with e=13. The exact test enumerates every residual row clause and all 2048 row paints: 0 blue short clauses, 30 red short clauses, 20 blue long clauses, 14 red long clauses; 5 short-satisfying paints and no full-satisfying paint. It independently verifies all 2380 four-sets of Paley17, both retained embeddings, row matching cardinalities and the cover. This explicitly demonstrates a genuinely necessary long constraint in a noncopy maximum-order replacement, rather than another identical-copy stress test.

## 3. Why this does not close the separated-scale obstruction

For k>=4, actual critical coverage gives each old e a fixed (k-1)-clique of each color through e, hence a fixed pair of (k-2)-clique certificates outside e. If E is a uniformly random h-subset of the original N vertices, conditional on e in E, the chance either chosen certificate is hit is at most 2(k-2)(h-1)/(N-1) by the union bound. If both survive, e is not individually deficient at q=k-3. Thus expected |S| <= 2(k-2)h(h-1)/(N-1)=o(h) on the previous separated-scale k-limsup sequence. The simple row-deficiency mechanism alone is therefore not a macroscopic bound at those deletions. Pairwise common-clique deficiency (69), or genuinely long compatible-literal conflicts after optimal short coverage, remains the relevant frontier. No conclusion about gamma_short at asymptotic scale follows from (71).

The abstract clause-paint gate and cardinal inequality are in drafts/ShortDeficiency.lean; no compiler acceptance is claimed before the pinned workflow returns. The finite example and asymptotic observation are written/computational mathematics only. Foundational cloning, deletion, common-neighborhood, Ramsey bounds, coupled moments, Support and MixedPins sources were rehashed at 19f0194d5b7e81d79b7095fd3855d92ac029555b and matched STATE and their exact receipts; the latest hosted receipt was inspected for the direct short-core stack. No independent subagent or local Lean binary was exposed. The full target still has two holes; no official parent verdict or PR.
