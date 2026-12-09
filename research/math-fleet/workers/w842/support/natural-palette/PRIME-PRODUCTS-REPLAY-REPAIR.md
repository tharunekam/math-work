# Prime-product native replay repair and distinct-product count (2026-12-09)

Parent: d4ca80b626c4829ed4b8ae5553fdb06330989b4b; Lean source blob 3808ff90e0ad66e005bfc02e10834114d8a4ad48 unchanged. Original construction and credits: see PRIME-PRODUCTS-1350697.md (Stacey, Weidl, Ranđelović, @ordinarybob and cited contributors). This is support work, not a new submission or root solution.

Native run [48178702252](https://github.com/tharunekam/math-work/actions/runs/48178702252), job 147875544579, completed Lean compilation of RegisteredPrimeProducts.lean and printed:
```
'Erickson.EnumeratedPalette.primeRow_max_divisor' depends on axioms: [propext, Quot.sound]
'Erickson.EnumeratedPalette.registered_prime_products_1350697' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Erickson.EnumeratedPalette.registered_prime_family_1350697' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Python then failed because split(", ") does not handle newline-wrapped axioms. Fresh import was not reached. Repair trims whitespace around individual comma-separated tokens, retains strict allowlist and checks matching theorem names and axiom sets on fresh import; rejects duplicate theorem reports. No Lean source changed. Full replay required before marking the native obligation complete.

## Distinct parameter pairs (conditional on the registered theorem)

Let L=1350697, B=1079521, A={1284,...,1299}. Each admitted anchor a supplies products n in (L,aB] divisible by a, using b=n/a. For any nonempty subset T of A the intersection consists exactly of multiples of d=lcm(T) in (L,B min(T)], so its size is max(0,floor(B min(T)/d)-floor(L/d)). Inclusion-exclusion over 65535 subsets gives 17,059,407 distinct products. Since g=n-L is injective and c=m+g, with 1040 independent m values, the new registered theorem covers at least 17,741,783,280 distinct (c,m) pairs from these 16 rows alone. This improves the fixed-row count by 16,620,162,000 pairs; the targets are disjoint from the earlier registered interval and two exceptions as stated in the original packet. No claim about the full union over all anchors, all-total coverage, official credit or root solution.

Independent exact segmented byte-array marking agrees with inclusion-exclusion (Python standard library, 2,000,000-element segments). Both algorithms ran locally with result 17059407; pairs 17741783280. The verifier is count_prime_products.py. This count uses the already written product theorem, not new Lean statements or new constructions. Owner review and successful fresh import remain required.
