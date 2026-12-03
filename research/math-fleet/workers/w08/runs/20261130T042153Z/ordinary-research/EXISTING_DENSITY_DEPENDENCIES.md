# Existing density proofs: exclusion from new submissions and reuse map

Inspected read-only in `tharunekam/open-math-agents`, at main snapshot
`3b6b263ff8e2e361638a5e5ba920cb7989d174dc` on 2026-11-30.
No other project repository was opened.

## The exact small-prime density target already has a direct proof

The selected repository already contains
[`proofs/Erdos396.erdos_396.R1.H2.R1.H3.R3.H2.lean`](https://github.com/tharunekam/open-math-agents/blob/3b6b263ff8e2e361638a5e5ba920cb7989d174dc/proofs/Erdos396.erdos_396.R1.H2.R1.H3.R3.H2.lean).

- Git blob: `fa05a40fa1fc69f8a9f88d9d943d36cf912a606c`.
- SHA256: `9b373e8db7beef7bb9888b301d1852118b11f85723245218bd8873c83c198ec6`.
- Size: 25,917 bytes.
- Its final `OMA.solution` proves the exact `R3.H2`, including every prime
  `p ≤ L`, arbitrary natural `L`, and the strict counting inequality.
- The proof establishes a periodic count of low maximal-digit strings, bounds
  their density geometrically, and unions over the finitely many primes.

**Do not claim or submit this target as a new closure.** This check establishes
the complete proof source's presence on main. It is not a new compilation,
axiom audit, or reconstruction of the historical checker artifact.

## Public reusable helpers in an existing child proof

The same snapshot contains
[`proofs/Erdos396.erdos_396.R1.H2.R1.H3.R3.H2.R1.H1.lean`](https://github.com/tharunekam/open-math-agents/blob/3b6b263ff8e2e361638a5e5ba920cb7989d174dc/proofs/Erdos396.erdos_396.R1.H2.R1.H3.R3.H2.R1.H1.lean).

- Git blob: `0f9cdfa6a195e657235bf97c17eb429d8264c2f0`.
- SHA256: `b64ad3374ae62d29b5061276d6a071e51fcda452edfff998efbca4dd6af7eb82`.
- Source credit: `@alecsadl3r-eng`.
- Import: `OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H2_R1`.

Its public theorem is exactly:

```lean
theorem W4.per_prime (p : ℕ) (hp : p.Prime) (L K0 : ℕ) :
    ∃ M : ℕ, ∀ N ≥ M,
      K0 * ((Finset.range N).filter (fun a =>
        (a + L).centralBinom.factorization p <
          ((a + L).descFactorial L).factorization p)).card < N
```

Other public declarations are `W4.card_filter_periodic`, `W4.card_dvd_shift`,
`W4.high_mod`, `W4.card_few_high`, `W4.high_le_factorization`,
`W4.factorization_desc_le`, and `W4.exists_pow_gap`.
In particular, its finite weighted count is

```lean
theorem W4.card_few_high (p : ℕ) (hp : 2 ≤ p) (K T : ℕ) :
    ((Finset.range (p ^ K)).filter
      (fun x => W4.high p K x < T)).card * 2 ^ K ≤
        2 ^ T * (2 * p - 1) ^ K
```

Here `W4.high p K n` counts positions `j < K` with
`p ≤ 2 * (n / p ^ j % p)`. The public Kummer helper bounds this count by
`n.centralBinom.factorization p`.

These are useful source-level dependencies. This audit has not established
that arbitrary proof files can be imported as modules by the submission
checker. Any extraction must preserve attribution and be compiled in the
actual receiving module; public names in a source file alone do not establish
an available compiled dependency.

The dyadic child proof also already exists:

- Path: `proofs/Erdos396.erdos_396.R1.H2.R1.H3.R3.H2.R1.H2.lean`.
- Git blob: `ef9362b8e205898f3da72aeb47f0f43e770a3a0a`.
- SHA256: `9a193dbb1fd12b2af6e355be6dd85f24164a6b047f6b59842e8d76e2bb98f43f`.
- Public namespace `OMAStepE396DyadicDensity`, including
  `v2_centralBinom`, `few_ones`, and `dyadic_density`.

## Erdős 728 is not a sound imported proof in this snapshot

No `Erdos728` proof or reduction module was found in the selected snapshot's
corresponding trees. The same-repository `data/fc_files.json.gz` entry
`FormalConjectures/ErdosProblems/728.lean` contains a theorem ending in `sorry`.
Its documentary link to an external formalization was not opened. The original
statement must not be used as a proved theorem here.

## Remaining exact gap

`reductions/Erdos396.erdos_396.R1.H2.R1.H3.R3.lean`, blob
`b5c911821475845ece65dfd3fcde6a2c1133c112`, makes the split explicit:
`H1` is the joint positive-upper-density input for consecutive governor
indices; `H2` is the already-proved small-prime density estimate. Our ordinary
quantitative strengthening does not provide the missing `H1` input.
