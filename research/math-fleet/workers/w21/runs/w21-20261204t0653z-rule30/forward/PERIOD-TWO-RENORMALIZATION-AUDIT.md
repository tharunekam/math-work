# Spacing obstruction to the proposed eight-column iteration

Theorem 14(1) in `fractastical/morpholib`, commit
`360850255e252c501959f84437372fb4eefeb415`,
`docs/RULE30_PRIZE_SUBMISSION.md`, blob
`a59a672efa0249886f7abe359839e10520341214`, lines 282–292, conditions
its eight-column identity on a gate `G` whose ones are spaced at least
three sites apart. Its transformed gate is `H(r)=G(r+2) xor G(r+4)`.

For any `i≥4` with `G(i)=1`, that spacing forces `G(i−2)=G(i+2)=0`.
Consequently `H(i−4)=H(i−2)=1`. The transformed gate has two ones
distance two apart. This happens on every infinite gate tiled by gaps
3 and 5. The spacing hypothesis is lost on the first transformation.

A direct check of the proposed complementary pairs at every eighth
column shows the same issue. Take the allowed gap-five gate
`G=(10000)` repeated, starting with a one. Its transform has ones at
residues 1 and 3 modulo 5 and has no adjacent ones. By a single valid
use of Theorem 14(1), the original columns 17 and 18 equal transformed
columns 9 and 10 in western depth notation. The document's own
no-adjacent-gate formulas on line 316 then give both bits zero at
phase zero. Direct evaluation gives the temporal words `0101011110`
and `0111100011`: start with `l_0(t)=t mod 2`, `l_1(2r)=1 xor G(r)`,
`l_1(2r+1)=1`, and repeatedly apply
`l_m(t)=l_(m−1)(t+1) xor (l_(m−1)(t) or l_(m−2)(t))` modulo 10.
Thus the extrapolated complement rule at this pair already fails in
the stated symbolic gap class. No singleton realization of this gate
is inferred.

Theorem 15(4), line 321, explicitly conditions each subsequent use on
spacing of the previous gate. The enumerated 6,973 words have length
44, with checks through depth 84. Item (3) on line 320 reports bounded
starting depths and onset times. These checks leave arbitrary starting
depths open. Theorem 19(2), line 396, also invokes family-wide erasure
at depth four. The cited Theorem 17(1), lines 351–353, assumes a run
of at least three ones; the alternating center has runs of length one.
The one-period prefix counts on lines 367 and 728 do not supply the
unbounded pre-exterior histories for an arbitrary onset time.

The verified counterexample addresses the iteration step. The possible
existence of another uniform bound on zero runs or a separate proof
excluding period two remains an independent mathematical question.
