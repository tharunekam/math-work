# Extended level-18 certificate table

This table gives 263 divisibility exclusions for the odd cofactor t in v₅₃(n) = 2¹⁸t when 53 is the unique repeated odd prime of a unitary perfect n. Each row records a seed, a path or two paths through forced prime divisors, and a terminal ordinary prime. The proof of the certificate rule is in the [23-row packet](../README.md).

The standard-library verifier checked 687 recursive Lucas certificates, 462 ordinary prime vertices, all seed congruences, and all successor edges and terminal obstructions. With the 11 earlier W154 divisors, the union excludes 69.885272572% of positive odd integers as possible cofactors at this level. That percentage includes the divisibility classes covered by the 23-row packet. Exact rational values and counts are in the [arithmetic receipt](arithmetic.json).

From this directory run `python3 ../verify.py certificates.json --expect-rows 263`. The finite certificate theorem in the companion Lean file enumerates 23 classes. The 263-row extension has an independent integer-arithmetic replay.
