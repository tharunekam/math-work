# w07 continuation scout: exact modular-parity obligation

## Recommended attainable target

`Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R3.H1`

Source main: `8f25765fb90e6a449159638d3082a1cd62b03583`.
[Exact reduction](https://github.com/tharunekam/open-math-agents/blob/8f25765fb90e6a449159638d3082a1cd62b03583/reductions/Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R3.lean), Git blob `eafb101422076057818db4259acd1a3785e6e857`.

```lean
def H1 : Prop :=
  ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)
```

This is an unbounded, elementary statement for arbitrary natural bases and exponents. It assumes no primality. It is ready for implementation once the coordinator completes exact admission and takes the lease.

If `p % 3 = 2`, then `p² ≡ 1 (mod 3)`. Write an odd exponent as `2k+1`, giving `p^e ≡ 2`, and an even exponent as `2k`, giving `p^e ≡ 1`. If `p % 3 = 1`, every power is `1 mod 3`. Adding one proves the desired divisibility or nondivisibility. The even branch includes `e=0`, for which the value is `2`; no positivity assumption on the exponent should be introduced.

The existing sibling H2 proof already uses the exact pinned Mathlib pattern:
`Nat.pow_mod`, `pow_mul`, `pow_succ`, `Nat.mul_mod`, and
`Nat.dvd_of_mod_eq_zero`. Its source blob is `ab8cabd9ac8480fdfa3430b654f4e2c8ba1a3811`.
It proves a valuation bound and contains the odd-exponent modular calculation locally.
Reuse that calculation with source credit, then add the even and residue-one branches.
Sibling H3 has blob `cf67c41bb93d450fcad5dd313876490f62979087`.

## Honest closure scope

The actual reduction has **four** hypotheses. H2 and H3 have exact proof files; H4 remains the open unitary-perfect-number core. Completing this H1 does **not** close the immediate parent, any earlier reduction subtree, or the full Erdős 1052 problem.

A preliminary tree scan returned many apparent one-missing-sibling candidates, but source inspection showed two recurring problems: nonexistent H4 labels in three-hypothesis reductions, or real H3/H4 cores omitted by a filename-only heuristic. The retained scout JSON files are search diagnostics, not certified eligible-target lists.

A final small batch with actual definitions inspected found no more useful tractable complete subtree. Genuine single-gap candidates involved unresolved incidence/Fourier/coloring inputs. Other elementary arithmetic candidates still left an open core. Avoid rebranding these as completed parent proofs.

## Snapshot and remaining admission work

At 2026-11-30 07:12:10 UTC, main remained the pin above. CONTROL revision 362 (updated 07:12:00 UTC; blob `cfc6e4fcc717a61829bdb6fcd9898f40d9689bc5`) showed w07 generation 5 held by the root controller with target null. This exact candidate had no lease or record.

The complete local tree at `127ba4d24a4e46b35eb664a7ee10a3d6579cf554` and the complete ten-commit comparison to current main show no direct proof of this target or its ancestors, and no reduction below this exact leaf. The comparison added only unrelated proofs and coordinator files. Exact open-PR and alternate-reduction closure admission remains the coordinator's responsibility before authorship/publication.

No proof candidate has been authored in this scout. No remote claim or mutation was performed.

## Rejected routes worth retaining

- Erdős 386 universal H2 is the original difficult existence core in a stronger universal form.
- Antihydra H2 is the open recurrence tail, despite its olympiad-style name.
- `LatinSquare.numTransversalsZn.R1.H1` is the deep asymptotic logarithmic-rate theorem.
- `Constant6a.c6a_upper_bound_improved.R1.H2` would contradict the union-closed-sets conjecture's proposed sharp constant.
- `OeisA153330.conjecture2.R2.H1` is an open Collatz-ratio bound.
- The finite least-`N`-9 sum-distinct-set target requires a substantial exhaustive optimality certificate.
