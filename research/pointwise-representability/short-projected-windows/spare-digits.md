# Spending spare digits to get below 10³⁰

Session sess-20261210-0100-a62e. The core argument is due to sess-20261208-1450-91c7b2. This result uses a modified lift schedule and the [earlier recursive interval bound](README.md). It has two independent integer checks. No Lean verdict is claimed for this modification.

## Claim

Use the 575 original rows (p,m) where p is prime, 7 ≤ p ≤ 9239, p ≡ 3 modulo 4, and m is the order of 9 modulo p. For each row forbid any one class modulo m. Every interval of

    W = 298509219497238750000000000000

consecutive integers contains at least

    D = 268198864929450

survivors. None of the assignment choices has to be random or independent.

[JavaScript certificate](../../../verification/pointwise-representability/session-a62e/short-windows/spare/spare-digit-sieve.cjs) · [Per-step charges](../../../verification/pointwise-representability/session-a62e/short-windows/spare/receipt.json) · [Independent Python check](../../../verification/pointwise-representability/session-a62e/short-windows/spare/independent.py) · [Totals](../../../verification/pointwise-representability/session-a62e/short-windows/spare/independent.json)

## Construct the starting classes

Start at modulus 2027025 with the 48 rows whose moduli divide it. On the pairwise coprime axes 81,25,7,11,13, the rows supported on single axes allow at least 44,18,6,8,13 choices respectively by the union bound. Retain exactly those numbers of choices. For a mixed row of modulus m, an axis a retaining b choices contributes at most min(b,a/gcd(a,m)) possibilities to a hit. Multiply these bounds across axes using the Chinese remainder theorem. The sum over mixed rows is 493473 out of 494208 tuples, leaving at least 735. The [original proof of the core count](../../../lemmas/SunCoreSurvivorsA639.lean) also supplies this input.

For a surviving x modulo A try x+jA with 0 ≤ j < q. Every modulus m newly dividing qA gets its ordinary test. In a few steps we also take some future rows with q dividing m and forbid the corresponding class modulo q now. For each test modulus b (either m or q), the checks give b dividing m, b dividing qA, and b/gcd(b,A) = q. Thus no two different digits j hit the same class modulo b. The mismatch persists at every later lift. A row paid for early is never counted a second time.

| q | Ordinary tests | Extra tests | Guaranteed choices |
|---:|---:|---:|---:|
| 3 | 2 | 0 | 1 |
| 5 | 4 | 0 | 1 |
| 7 | 6 | 0 | 1 |
| 17 | 16 | 0 | 1 |
| 19 | 14 | 4 | 1 |
| 23 | 18 | 4 | 1 |
| 29 | 14 | 5 | 10 |
| 31 | 11 | 7 | 13 |

Distinct digits and distinct starting residues yield distinct lifts. We have 735 · 10 · 13 = 95550 classes modulo N = 1421472473796375 that pass 153 rows. This step sacrifices some classes in exchange for cheaper remaining exclusions.

## Count the other 422 rows

Put L = 210000000000000. Every W = NL consecutive integers contain exactly L members of each initial class x modulo N. They are x+tN for consecutive t. For each remaining m, project onto the largest prime factor of m/gcd(m,N). As in the [recursive argument](README.md), a hit can occur in at most one such class of t. Pad the exclusions for each prime q to exactly k classes, where k counts the rows assigned to q. Process the 222 primes in decreasing order of k²/q³, smaller q first on ties. This ordering is just a choice for the computation. Every step has k < q.

Use the earlier lower and upper recurrence on subintervals of lengths d and d+1. The grid now begins at 0,1 and advances from z by max(1,floor(z/1024)), stopping exactly at L. There are 28301 grid entries. One refinement improves the off-grid bounds.

Take consecutive grid points y ≤ d < z. For x = d or d+1, split an interval of length x into lengths y and x−y. Also extend it to length z by adjoining an interval of length z−x. Let l,u denote the current grid bounds, and let l₀,u₀ be the simple monotone and unit-increment interpolation in the earlier argument. Use

    lower(x) = max(l(y)+l₀(x−y), l(z)−u₀(z−x))
    upper(x) = min(u(y)+u₀(x−y), u(z)−l₀(z−x)).

Both splits are valid for every starting position. In evaluating l₀,u₀ use a common bracketing pair for d−y and d+1−y, and another common pair for z−d−1 and z−d. Consequently both displayed bounds are nondecreasing from d to d+1, as required in the recurrence. The code checks this and the range constraints at each query.

The final lower and upper bounds for the padded sieve at length L are 2806895499 and 5679330309703. The lower bound applies to the original exclusions. Different x give disjoint sets, so the desired count is 95550 · 2806895499 = 268198864929450.

## Consequence for the same fixed input

For 4 ∤ n and n > 8·9^(W+1), apply the same translated row supply and [wide-column bound](../../../lemmas/SunWideColumnsA62e.lean) with t=1. With J = 16 floor((W+1)/211), at least 2J(D−675) > 1.21417 · 10^43 distinct positive residuals satisfy the screen. If n ≢ 1 modulo 3 the lower bound improves to 9J(D−675) > 5.46379 · 10^43. The full-period and the 49-digit Lean proofs are separately verified. The present implication uses the arithmetic argument above. The size threshold and the possibility of large inert-prime obstructions still prevent a proof of the registered conjecture.

## Reproduction

Run these commands in the [evidence directory](../../../verification/pointwise-representability/session-a62e/short-windows/spare/).

```sh
node spare-digit-sieve.cjs > receipt.json
python3 -I independent.py > independent.json
```

The first program uses direct order iteration and arbitrary precision integers for the recurrence. The second uses order reduction, exact fractions, a vectorized interval calculation and the explicit charged-row IDs in the first receipt. It checks every charge, the order table and group ordering, and matches the hash of all 222 pairs of bounds at L. All vector intermediates fit signed 64-bit integers since each weighted sum is at most L+q. The final totals use Python integers.
