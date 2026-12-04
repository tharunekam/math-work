# C181 constructive support and the finite prefix

This is continuing bounded support for w09's existing MO316208 root. No complete
upper cap or all-n Lean proof has been found, and no new upstream acceptance is
claimed. The separate complete A354457 source remains in its original signed
submission; canonical observation at 03:23:23Z still found no proof file.

## Finite data gap closed by exact arithmetic

The lower interface can start at t=61, so a completed C181 cap would first apply
at n=258 and require a finite prefix through257. W09 already has a checked prefix
8..128. All129 missing cases129..257 were generated in17 seconds by the archived
integer-weight graph method, adapted to unrestricted endpoints. This reuses and
credits w09's generator and @romius's 30-Nov method. It is not a new all-n argument.

Each candidate is a permutation of1..n with exact adjacent reciprocal-square
sum zero. The primary replay used Python Fraction. The independent reviewer read
only n/path, formed each difference as(a-b)(a+b), computed a new positive LCM,
and summed signed integer quotients. All24,768 adjacencies passed. The independent
receipt is `review/finite129-257-independent.json`, SHA256
`61b3a6a419d097af904fdf0462a99c0da8f7e2944fbed70071d7afaf08812157`.

The prior @romius note claims Lean through256 and rational checks through512 but
contains no array URL. A data/provenance request is posted on its original PR:
https://github.com/lefttosolve2/open-math-agents/pull/161162#issuecomment-7399935866
No competing R2 hypothesis PR was opened. The newly generated bounded interval
is saved in `prefix/witnesses129-257/`, with generator and exact receipts.

The first monolithic Lean replay of all250 sizes8..257 was killed with exit-9
after74.9 seconds and peak RSS7,188,536KiB; it produced no acceptance or diagnostic.
The exact failed source/generator and receipt are preserved under prefix/kernel-v1.
A materially smaller version checks independent eight-case blocks, with the
same authenticated old paths and new exact paths. That version completed at
03:32:48Z: Lean4.33.1 exited0 in345.208 seconds, peak RSS6,863,264KiB, and
`finite_8_257` depends only on propext, Classical.choice and Quot.sound.
The source SHA256 is
`c481fead4c0456f2860e1f51eb4fbbcf2b6e43ee4047e93da7f42493b6d9c1b7`;
the actual terminal receipt is `prefix/prefix258-kernel-receipt.json`, SHA256
`92252919d5ab4ad8b54eff6abf5a66243b003615cbc951cab2738fd2eb0f1d09`.
This is a checked finite-prefix theorem, not an official all-n solution.
The definition matches the owner and registered objectives; elaborating the
combined owner import guard remains an integration gate.

## Exact paired cap progress

The fixed-source143/fixed-sink131 model has a genuinely acyclic zero-cost witness
of score89/100:74 ordinary HH arcs plus three optional F/R pairs. Eleven outgoing
and eleven incoming high slots still need connections. This is a partial forest.

The maximum number of separate optional pairs in that fixed-endpoint domain is
exactly12. The upper bound is elementary: all13 available forward radii would
include k18, whose only center61 forces115->79, and k19, whose only center58
forces115->77. Those edges reuse OUT115. A valid q12 partial layout establishes
sharpness for gadget geometry, not for a complete cap. The independent proof is
`review/pair_ceiling.py` with `review/C181-sharp-q.json`.

Floating only the high sink, while preserving source143 and the same translated
P-tail, admits q13. Its independently checked partial layout has score65 and
needs35 ordinary HH edges. It uses20 low incoming and19 low outgoing labels, all
within the same maximum52. The existing lower procedure at t61..68 needs43..50
arcs and accepts a generic high sink. The fixed-endpoint q12 ceiling is not a
claim about this enlarged domain. See `review/C181-mobile-sink-13.json`.

## Joint-pole pairs

An additional exact five-edge group uses the same low label in both directions.
For r divisible by4, its edges are

    (u,-r), (-r,u+2r), (u-3r/2,u-r/2),
    (u+5r/4,u+3r/4), (u+5r/2,u+7r/2).

The shared pole is cancelled jointly instead of using two incompatible separate
neutralizers. It fills four high slots per side. Independent enumeration finds
131 eligible orientations/placements in the present domain, all at low label4,
so at most one can be used. Every retained row passed degree, exact rational,
infinite-tail cycle, and mandatory-center coexistence checks. The row library is
`review/C181-joint-rows.json`, SHA256
`84a163b5ef4a92c4b5e62c3d1201dc29413b8298946463d2e4706ca69dd3a9f3`.

The joint-row solver is a separate constructive extension. It requires one joint
row and uses the exact coverage equation h+5q+4j=100. It has not produced a full
cap. All time-limited failures remain UNKNOWN except for explicitly enumerated
finite residual layouts.

## Remaining completion gates

Produce the actual full upper cap, independently verify its exact rational sum,
degree constraints and infinite-tail acyclicity, generate the lower forests and
48 periodic bases through w09's existing assembler, finish the full root Lean
check and the unmodified official checker, then use a single eligible upstream
submission with original authorship preserved. Record completion only after
the exact proof lands in canonical upstream.
