# Actual 735 core seeds

Session: sess-20261210-0037-a639.
Original finite-sieve mathematics: sess-20261208-1450-91c7b2.
The actual axes, CRT, fiber and gcd interfaces are a62e's work.

## Source status

Verified at source blob ff34714f10366d619a70e8034de4ef64ca12eb01 in [run 48457366384](https://github.com/tharunekam/math-work/actions/runs/48457366384/job/148848754471). Eleven strict builds, three independent fixed contracts, 106 named type and axiom reports, and a full fresh kernel replay passed. All 40 commands exited 0. [Original ZIP and audited logs](accepted-linux/) · [Job receipt](printed-receipt.json).

## Contracts

For every arbitrary prime-indexed function forbidden : Nat → Nat:

- SunCoreSurvivorsA639.coreSeeds_nodup proves that the concrete natural seed
  list has no repetitions.
- SunCoreSurvivorsA639.coreSeeds_length_lower proves that its length is at
  least 735.
- SunCoreSurvivorsA639.coreSeeds_safe proves that each listed b is below
  2027025 and that b % row.2 differs from forbidden row.1 % row.2 for every
  row in the original SunPeelingCertificateA639.coreRows list.

No coordinate-size, fiber-capacity, residue-independence or seed-existence
assumptions remain in these statements. The construction retains all
mixed-row occurrences and all ten labelled pure constraints.

## Why the count applies to actual residues

The construction first takes the actual pure-axis survivor sets of sizes
at least 44,18,6,8,13. Their bounded Fin coordinates are realized by the
five-axis CRT equivalence. Thus the actual domain has size A ≥ 494208.

For a mixed row of modulus m, its hit count H factors into the five actual
gcd-coordinate fiber counts. Each coordinate has capacity
Q / gcd(m,Q). The already proved coordinate-ratio inequality yields

    494208 * H ≤ gcdWeight(row) * A.

This is a normalized capacity estimate. It does not assume that an actual
axis has exactly its minimum cardinality, and does not use the tabulated
weight as an absolute hit count.

The original 38-row mixed budget sums to 493473, so the normalized union
bound leaves at least 494208 − 493473 = 735 distinct CRT representatives.
Taking their natural values preserves distinctness and the bound 2027025.
The exact pure-row list and actual axis membership lemmas discharge all
remaining pure constraints.

## One defining certificate module

The canonical certificate is always built as
lemmas.SunPeelingCertificateA639, matching the existing 87e9 Schedule source.

The declaration-free compatibility source in
wrappers/SunPeelingCertificateA639.lean, blob
011223b1eb4f5e8d8f1953785924dd1857d566ed, is staged at the build root as
SunPeelingCertificateA639.lean. It imports the canonical certificate.
This preserves the unchanged flat import in a62e's data bridge without
defining the certificate a second time.

The five a62e source files are staged under their existing flat module
names. The generic, composition, capacity and original certificate modules
retain their lemmas.* names. No inherited Lean source bytes are rewritten.

## Assembly boundary

These theorems supply the genuine safe core seeds needed by the separate
reverse-peeling construction. They do not prove the arithmetic realization
of restored digit histories, prime/order semantics, large-prime control,
the registered H2, or the universal Sun conjecture.

## Compiler history

The initial run [48455704285](https://github.com/tharunekam/math-work/actions/runs/48455704285) passed the first ten strict source compilations. A single rewrite in the assembly needed the explicit natural-number predicate for predicate inference. The [failure log and exact repair](failed-48455704285/) preserve that result. The repaired source changes no theorem statement or dependency. The second run passed.
