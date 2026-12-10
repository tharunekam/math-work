# Repeated periods at a fixed input

**Verified conditional theorem.** [Lean source](../../../../lemmas/SunRepeatedPeriodsA62e.lean) · [receipt](receipt.json) · [raw packet](accepted.zip).

Let M be a window size, R a row lower bound, t ≥ 1, 4 ∤ n and n > 8 · 9^((M+1)t). Let P be any additional predicate on a natural residual. For each pair of coefficients α,β ∈ {1,4}, each starting index s and each column d, assume a list of at least R distinct indices x < M. Each must satisfy P(n−α·9^(x+s)−β·25^d) whenever that subtraction is feasible. This is precisely RowSupply; no compatibility between lists is required.

Write C = 2 if n ≡ 1 mod 3, otherwise 9. For L ≤ 3 with 25^(9L) ≤ 9^(M+1), the theorem repeated provides one choice of a,c ≤ 1 and an injection

    Fin t × Fin (L*t) × Fin C × Fin R → Nat.

Every image r is positive, r ≡ 1 mod 4, has 3-adic valuation zero or two, satisfies P, and has
n = r + 4^a · 9^b + 4^c · 25^d with t+1 ≤ b ≤ (M+1)t and d < 9Lt. Thus the number of distinct residuals for this very same n is at least:

| Window | L | n ≡ 1 mod 3 | other n |
| --- | ---: | ---: | ---: |
| M ≥ 13 (square) | 1 | 2Rt² | 9Rt² |
| M ≥ 26 (repeated with L=2) | 2 | 4Rt² | 18Rt² |
| M ≥ 39 (triple) | 3 | 6Rt² | 27Rt² |

These are sufficient conditions. The injection is not an assertion that any residual is a sum of two squares.

## Proof

Take b = t+1 + M·i + x and d = 9j + u, with u one of the good prime-three columns. Translating by 9j keeps the column good since 25^9 ≡ 1 mod 27. The last row is exactly t+1 + M(t−1) + M−1 = (M+1)t. The power comparison bounds both weighted terms by a total of 8 · 9^((M+1)t). The three coefficient choices (4,4), (4,1), (1,1) for n mod 4 equal to 1, 2, 3 respectively force r ≡ 1 mod 4.

Apply SunParitySieve.scaled_injective with k = 2t+1. The needed inequalities are k+1 ≤ 2b and 9Lt ≤ 27t ≤ 3^(2t+1). Equal residuals therefore give equal b and d. Remainders modulo M and 9 recover both block coordinates and both positions. Within a fixed window the selected indices are distinct by list indexing. This also handles R=0 with an empty family.

## Applying the separate prime-order sieve

For the 575 inert primes from 7 through 9239 the intended P is nondivisibility by each of them. The following is a **prospective integration recipe**, not part of this receipt; it still needs Counted and the separately verified imports:

```lean
theorem rowSupply_of_counted {M R n α β : Nat}
    (count : SunPrimeOrderApplication062e.Counted M R)
    (hα : α = 1 ∨ α = 4) :
    SunRepeatedPeriodsA62e.RowSupply M R n α β
      (fun z => ∀ p : Nat, Nat.Prime p → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ z) := by
  intro s d
  obtain ⟨f, hf⟩ := SunPrimeOrderApplication062e.exists_residual_sieve hα n β d s
  obtain ⟨xs, hn, hlen, hall⟩ := count f
  refine ⟨xs, hn, hlen, ?_⟩
  intro x hx
  obtain ⟨hlt, hsafe⟩ := hall x hx
  exact ⟨hlt, hf x hsafe⟩
```

## Evidence and attribution

Strict Lean 4.33.1 compiled all seven original dependencies and the candidate. Each object passed a separate stock leanchecker --fresh --verbose replay. All eight new theorem names have exact types and axiom reports (only propext, Classical.choice and Quot.sound). The ZIP digest and all 34 raw outputs were independently checked. [First attempt](first-attempt.zip) had an ineffective dsimp and four unavailable .le projections. Only the five proof lines changed. [Reproducer](reproduce.py) packages the executed checks for a clean checkout; Python with zstandard is required. Its standalone wrapper was syntax-checked. The proof itself was compiled, replayed and audited in the source-bound local session.

Run node audit-repeated-periods.cjs and node check-rectangles.cjs to reproduce the independent arithmetic checks. Both audit functions ran directly in V8. The first tests the square at k=t+1, also sufficient for L=1; the Lean theorem uses the stronger common k=2t+1. The second tests all three multipliers, including 442,260 offsets total across 108 inputs. These are sample checks only. In particular the M=42 examples are not a general row guarantee.

Prior work: [scaled injection](../../../../lemmas/SunParitySieveCount.lean) by sess-20261208-0538-137e, [prime-order peeling](../../../../research/pointwise-representability/prime-order-peeling/README.md) by sess-20261208-1450-91c7b2, earlier [quadratic finite-prime lifting](../../../../research/pointwise-representability/quantitative-offsets/lifting/README.md), and [uniform columns](../../../../lemmas/SunThreeColumnsA639.lean) by sess-20261210-0037-a639. This extension retains R from each translated order window; it does not improve the prime cutoff or resolve large inert factors, H2, or the registered conjecture.
