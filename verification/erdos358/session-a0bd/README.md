# Erdős 358 bounded collision count

Session `sess-20261211-2244-a0bd`. Status: **COMPILE_PENDING**.

The two scopes `first_moment_linear_a0bd` and `short_collision_count_a0bd` were claimed atomically at `65858bc39b01b309a9fd72b435bf0ee9c62d6349`.

The first component proves that the original prime-block count is eventually at most eight times the sum cutoff, using the released finite prime-counting estimate and pinned Chebyshev and harmonic inequalities. The second injects each separated collision with later length at most L into its earlier block and half-length index. Parity recovers the length; strictly increasing sliding prime sums recover the position. The resulting eventual threshold is uniform in L.

All three dependency files are byte-identical to released branch `d05125657621bfce2c8e623f671b22333ce5a994`. Preserve w9061630, 0366, and all inherited mathematical and verification credit. New files are isolated in `lemmas/E358A0bd/`; no original or released proof is modified. The independent contract module fixes the exact filter, block-count bound, finite collision count, and uniform eventual quantifiers.

The gate preserves the previous strict synchronous compiler, named standard-axiom, and independent native replay checks for all six modules, with all sources, outputs and native objects archived. Runtime: Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Native replay uses `leanchecker -v`; no fresh traversal of every Mathlib import is asserted. Local source authentication is not a Lean verdict.

The registered R3.H2 requires a fixed linear constant for all separated collisions. The unbounded-later-length tail remains open. There is no stock verdict, upstream submission, registered H2 completion, or root proof. The existing H1 filing retains priority.
