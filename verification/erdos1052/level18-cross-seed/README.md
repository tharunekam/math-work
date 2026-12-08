# Odd cofactors at level 18 of the exponent of 53

Let n be unitary perfect and let 53 be its unique repeated odd prime. Write the exponent of 53 in n as 2¹⁸t, with t odd. Each of the 23 integers in the Lean declaration `Level18CrossSeed.forbiddenDivisors` is excluded as a divisor of t. The argument places no restriction on the exponent of 2 in n.

For d in the table put m = 2¹⁸d. If d divides t, the exponent of 53 is an odd multiple of m. Any odd prime q with 53ᵐ ≡ −1 modulo q therefore divides 53^(2¹⁸t) + 1. This is one factor in the product of the unitary divisor sums of the prime powers of n. That product is 2n, so q divides n.

Each ordinary prime p on a recorded path differs from 2 and 53. Once p divides n, its exponent is one. Every odd prime divisor of p + 1 must then divide n as well. Each certificate ends in one of two ways. Either the square of an ordinary prime r divides p + 1, or two distinct ordinary primes p and s with known membership each supply r. In the latter case (p + 1)(s + 1) divides 2n. Both endings give r² dividing n, contrary to the hypothesis on 53.

For d = 9 the seed is 7,464,222,720,001. Its successor 17 supplies 3² through 17 + 1 = 18. For d = 197 two seeds, 103,284,737 and 67,651,502,081, both supply 3. The second example illustrates the two-seed method without any intervening path.

The 23 classes and W154's earlier 11 exclude 62.585490643% of positive odd **integers** as possible cofactors in this case, an increase of 10.935227484 percentage points. The verifier computes the density exactly with rational arithmetic. The remaining cofactor classes and the uniform bound on the exponent of 2 in Erdős 1052 are open.

## Reproduce the arithmetic

From this directory run the following command. Python's standard library suffices.

```bash
python3 verify.py --expect-rows 23 --lean ../../../lemmas/Level18CrossSeed.lean
```

The [certificate data](certificates.json) give each path, each final prime, and recursive Lucas primality witnesses. The [arithmetic receipt](arithmetic.json) binds the checked table to its Lean source digest. [Lean source](../../../lemmas/Level18CrossSeed.lean) · [pinned Lean replay](https://github.com/tharunekam/math-work/actions/runs/47988842574) · [W154's baseline](../../../research/math-fleet/workers/w154/valuation53/odd-parts/ODD-COFACTORS.md).
