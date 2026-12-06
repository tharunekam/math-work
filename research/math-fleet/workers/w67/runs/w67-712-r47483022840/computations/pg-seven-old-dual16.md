# Seven-defect old-row integer dual screening at budget 16

The necessary seven-defect screen retained 12,273 orbit classes (63,984,336 labelled masks). For each representative D the old uncovered rows are indexed by the five-point sets containing no surviving collinear triple. For every noncollinear extra triple t, let A(t) be the old rows containing t. If nonnegative integer weights w satisfy sum_{q in A(t)} w(q) <= B for all t, every extra-cover with at most 16 triples has total row weight <= 16 B. Therefore sum_q w(q) > 16 B is a rigorous exclusion. Floating point HiGHS proposes weights only; all inequalities are recomputed with exact unbounded Python integers before accepting an exclusion. Unknown cases remain eligible.

Actual successful execution (exit 0):
```
{"tested":12273,"excluded":1926,"excluded_labelled":10052172,"remaining":10347,"remaining_labelled":53932164,"solver_failures":0}
```

Source commit 295e1be80c1de47e6b81507254f17c3cd9076282, blob c4cf257af9f61d7ed954f642861263412911264f, SHA256 fe431ff29a07937f73ff77ef3c28fe859d8b60e103d442d054a9c734f8309a1a. Summary stdout commit 776549543ca661b7ceb713b0ac639c7009e9bb7b, blob 1f2cabc111512be16a407ba915679e07f931b7b5, SHA256 dd25d0362f00900a2327463440a1172bb658441a569b02b182e432e8df4e8ddf. Empty stderr. SciPy 1.17.0. Command: OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONWARNINGS=ignore timeout 110 python seven-old-dual16.py seven16.stdout seven-old-dual16.cert.jsonl >seven-old-dual16.stdout 2>seven-old-dual16.stderr.

The full certificate JSONL (1926 certificates, 416200 bytes, Git blob 9fe65d8fee4a7a3ba3898746cd8d21ee27e637b2, SHA256 ba3ae26284a62c8af809889e272bc613f19af3765b0319ea5b545e8fb3304d9d) was produced and preserved in the execution sandbox, not yet uploaded to GitHub. Reproduce with the exact sources in this directory.

One concrete pilot, seed 2116650, orbit 2808, 77 rows: support (row mask, weight) = (213,1),(230,3),(316,3),(341,1),(405,1),(453,1),(465,1),(468,1),(555,3),(716,3),(790,3),(1441,3),(1617,3),(2131,3),(2441,3),(3348,3),(4185,3),(4483,3),(5170,3),(5316,3),(6158,3). The 21 nonzero entries have total 51; each of the 234 extras hits weight at most 3, hence 51 > 48. The pilot is also encoded in FiveCoverPGMixedDual.lean, blob 941748385ca99c9ee51a570ab6d2874adbc20638, awaiting pinned checker 47707747780. The generic mixed bound is T B + E L when link columns have bound B, extra columns bound B+L, total count <= T, and extra count <= E.

This is a necessary hereditary screen, not exclusion of all eleven-defect masks, not an unrestricted extremal theorem, and not an explicit limiting density. Next: use the surviving seven-mask orbit filter in eight-through-eleven enumeration, then test joint old/link residual covers. No root submission.
