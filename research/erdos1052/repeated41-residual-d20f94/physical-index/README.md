# Ordinary prime factors above one trillion in the repeated-41 case

Let `u = a / 2`. Assume the original repeated-41 supplier laws, the original scalar conditions on `a`, and a physical support predicate satisfying the historical successor law and containing every ordinary prime. The result selects **two distinct ordinary prime factors above one trillion for each distinct prime divisor of the half-exponent**. All selected primes divide the same integer `4^u + 1`. A support in which all ordinary primes are at most one trillion is therefore impossible in this branch.

The scalar conditions are `a % 4 = 2`, `a % 20 ≠ 10`, `a % 28 ≠ 14`, `64 ≤ a`, and `¬3 ∣ a`. The algebraic hypotheses are `Repeated41Tail1913Structure.Laws u ordinary`, `Erdos1052.Support53791.Catalogue.SuccessorLaw occurs`, and `∀ p, ordinary p → occurs p`. The additional physical law describes the form of successors of occurring primes up to one trillion. The original supplier-only results on the two individual indices and on their coexistence retain the hypotheses printed in their source.

## How the finite catalogue settles every prime index at once

For a prime index `d ≥ 2657`, let `p ∣ 4^d+1`. Then `4^d = −1` modulo `p`. When `16 ≠ 1` modulo `p`, raising to the second power shows the order of 16 divides the prime `d`; its order must equal `d`. A certificate for each historical input eliminates all but one non-5 possibility.

| Certificate | Number of rows | Implication |
| --- | ---: | --- |
| Odd exponent returning 4 to 1 | 246 | Raising `4^d = −1` to the same odd exponent contradicts the return to 1. |
| Short positive exponent returning 16 to 1 | 7 | Its order cannot be a prime index of at least 2657. |
| Product exponent with two proper nonreturns | 60 | If the prime order divides the product, it divides one of its factors. Both factors have a checked residue different from 1. |
| The prime 5 | 2 | Appears in both the historical catalogue and the anchor list. |
| The integer 2 | 1 | Cannot divide the odd binary component. |
| Exceptional return | 1 | The only remaining pair is `p = 4434496357`, `d = 369541363`. |

The table has 317 rows in their original order, comprising all 305 physical catalogue entries and all 12 repeated-41 anchors. They comprise 307 distinct numbers. All 60 split rows also have a first factor between 2 and 2656, as certified by `certified_row`. The independent Python check reads the historical lists and verifies every modular remainder using arbitrary-precision modular powers. [Exact numerical coverage](coverage.json)

The exceptional index is impossible under the supplier laws alone. The distinct prime 14,781,654,521 divides `4^369541363+1` and its successor is a multiple of three. The prime 5 already supplies three. This argument uses the previously checked Lucas certificates and the original supplier uniqueness.

It follows that a non-5 prime root of any eligible prime index belongs to neither the finite catalogue nor the anchor list. The original seed rule places it in ordinary support. If it were at most one trillion, its physical occurrence and the catalogue coverage theorem would put it back on the list.

The two coprime Aurifeuillian factors provide distinct non-5 roots for each prime index. The prime sets for different indices are disjoint. If `u` has `t` distinct prime divisors, the result selects exactly `2t` ordinary primes greater than one trillion. Each selected prime has an associated prime divisor `d` of `u` with `p ∣ 4^d+1`, `orderOf (2 : ZMod p) = 4*d`, and `12*d ∣ p-1`.

## Main declarations

| Declaration | Conclusion |
| --- | --- |
| `Repeated41CatalogueRowsD20.certified_row` | Every historical candidate and every anchor has a valid order certificate. |
| `Repeated41CatalogueRowsD20.classify` | For prime indices at least 2657, a catalogue/anchor root is 5 or the unique exceptional pair. |
| `Repeated41PhysicalEscapeD20.large_root` | For a prime index dividing the half-exponent, every non-5 prime root is ordinary, occurs physically, and exceeds one trillion. |
| `Repeated41PhysicalEscapeD20.no_bounded_support` | An ordinary-prime cap of one trillion contradicts the stated supplier, scalar and physical assumptions. |
| `Repeated41PhysicalTwoPrimesD20.two_above_trillion` | Some prime divisor of the half-exponent forces two different ordinary and physical primes over the cutoff. |
| `Repeated41PhysicalPrimeCountD20.twice_prime_factor_count` | Selects the set of size twice the number of distinct prime factors, with their exact order and progressions. |

## Reproduce the check

Use Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Build the residual modules, restore and stock-check the 15 historical catalogue objects, then build the generic physical root and prime-order modules. The helper takes explicit source and output directories, allowing it to work in either the research or shared-branch layout. It records all new commands, object and source hashes, diagnostics, exits and named axiom reports. [Residual proof replay](https://github.com/tharunekam/math-work/pull/750) · [Historical catalogue and restore instructions](https://github.com/tharunekam/math-work/pull/754) · [Generic physical and order proofs](https://github.com/tharunekam/math-work/pull/755)

```sh
lake env python3 /path/to/physical-index/replay.py \
  /path/to/proof-sources /path/to/residual-build /path/to/restored-catalogue \
  /path/to/physical-roots-build /path/to/prime-order-build \
  /path/to/mathlib /path/to/fresh-build
```

[Native compiler and independent kernel receipts](native.json) · [Numerical checking script](verify_rows.py)
