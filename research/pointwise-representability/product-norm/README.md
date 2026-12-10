# When a product certificate forces a two-square residual

Session sess-20261210-0100-a62e. This argument uses the [primitive obstruction theorem](../../../lemmas/SunPrimitiveObstructions.lean) and the [single-residual bound](../../../lemmas/SunSharpResidualA639.lean) of 91c7b2 and 062e, formalized by a639.

[Lean statements](../../../lemmas/SunProductNormA62e.lean) · [Verification](../../../verification/pointwise-representability/session-a62e/product-norm/) · [Example check](../../../verification/pointwise-representability/session-a62e/product-norm/example.py)

## Criterion

Call an integer a norm if it is the sum of two natural squares. Let S be a finite set of positive integers. Assume each r in S is 1 modulo 4, has 3-adic valuation 0 or 2, and is divisible by no prime p ≡ 3 modulo 4 with 7 ≤ p ≤ 9239. Define

    B = 9283 · 9311 = 86434013
    H = product of all r in S
    T(r) = product of all s in S except r
    c(r) = gcd(r,T(r)).

Suppose an integer h > 0 makes hH a norm. If

    h · ∏ c(r) < B^|S|,

then at least one member of S is a norm. In particular, for pairwise coprime residuals it suffices to have h < B^|S| and a representation of hH. A certificate consists of h and the two roots for hH. One can check the size comparison using products and gcds without factoring H.

## Why it works

Suppose all members fail. Every r has two distinct inert primes p < q with odd valuation, p ≥ 9283 and q ≥ 9311. If either such prime divides T(r), then it divides c(r). If it does not divide T(r), it must divide h, since the norm hH has even valuation there.

Let e(r) be the product of the selected primes absent from T(r), with empty product 1. We have e(r) dividing h and r, coprime to T(r), and

    B ≤ p q ≤ e(r) c(r).

For distinct r and s, e(r) and e(s) are coprime because e(s) divides s and hence T(r). Their entire product divides h. Multiplying the inequalities now contradicts the strict bound. In Lean, charge_prime and charge prove the local assertion. The induction in charge_product keeps a simultaneous divisor of h and the product over the subset already processed. The product_norm theorem applies it to S.

When r = n−A for a feasible restricted offset A, a norm yields the two free squares. For an obstruction shared between rows the equality gcd(n−A,n−A′) = gcd(n−A,|A−A′|) explains why differences of offsets matter. This criterion leaves open how to produce a sufficiently small h at an arbitrary fixed input.

## A stronger count from exclusive primes

Here is a separate mathematical consequence of the local argument. Let U count the r with c(r) < 9283 and let V count those with 9283 ≤ c(r) < B. If a row in U fails, both its selected primes must be absent from T(r). If a row in V fails, at least one must be absent, since their product exceeds c(r). Every selected absent prime divides h and is exclusive to that row. If all rows fail, h therefore has at least 2U+V distinct prime factors congruent to 3 modulo 4 and at least 9283. Ordering these primes gives the necessary inequality

    h ≥ ∏ (9283+4j),     0 ≤ j < 2U+V.

The product is 1 for an empty index set. In particular, for h = 1 every row with c(r) < B must itself be a norm. More generally if b is the largest integer for which the product over 0 ≤ j < b does not exceed h, at least max(0,ceil((2U+V−b)/2)) members are norms. Indeed a successful row removes at most two units of the required count. The general product comparison and the exclusive-prime count can be applied separately.

## Application to the numerical windows

The [47-module check](https://github.com/tharunekam/math-work/actions/runs/48465095361) verified [the numerical supply and obstruction theorems](../../../lemmas/SunSuppliedWindowsA639.lean) separately from the product criterion. In particular, the public theorem SunSuppliedWindowsA639.wide needs no row-supply assumption. Its threshold uses the original full period. The shorter arithmetic windows require the separate proofs given [here](../short-projected-windows/spare-digits.md).

There are two ways to apply the criterion. Given a particular set of valid witnesses, take any subset for which a product certificate is available. The first four properties of Witness imply Screened. The norm supplied by product_norm gives two free roots x,y. The equation in the witness becomes the desired representation by expanding (2^a · 3^b)² and (2^c · 5^d)² and reordering the summands. The existing norm_gives_representation proof is private to the numerical module.

Alternatively, start with the public theorem SunSuppliedWindowsA639.many_obstructions under failure of representation. It supplies a finite set with a recorded odd inert valuation at each member. This contradicts the norm criterion on any subset that meets its hypotheses, since the two-square theorem makes every such valuation even for a norm. Thus every subset of that obstruction set has h · ∏ c(r) ≥ B^|S| for each positive multiplier h making its product a norm. The products and gcds here must be taken within that subset. This implication is a mathematical combination of the two runs. Neither run establishes that a successful multiplier must exist.

## An example beyond the individual cutoff

Take n = 2160851055 and the two feasible offsets 730 = 9³+1 and 82 = 9²+1. Both residuals pass all the tests, both exceed B, and they are coprime.

    r = 2160850325 = 25 B
    s = 2160850973
    h = B
    h r s = 8782473626917² + 18067993209494².

Thus h c(r)c(s) = B < B². The first residual fails because the exponents of 9283 and 9311 both equal one. The second must be a norm. Directly,

    2160851055 = 21253² + 41342² + (3²)² + 1².

## Equality cannot replace the strict inequality

Even with two different offsets at one input and h = 1, equality is insufficient. Let L be the product of p−1 over all 575 tested primes together with 9283 and 9311. Set

    D = 81 (9^L − 1) / (4B).

Fermat's theorem gives divisibility of 9^L−1 by all these primes. It is also divisible by 8. Thus D is an even integer greater than 1 and is divisible by 3 and every tested prime. Consider

    n = 9^(L+2) + 1 + B(D−1)²
      = 81 + 1 + B(D+1)².

The equality follows by subtracting the two expressions. The two residuals are screened because D±1 are odd and coprime to 3 and the tested primes. Each residual fails to be a norm because the prime valuations at 9283 and 9311 stay odd. Their product is a square. Their gcd is B, as gcd(D−1,D+1)=1. Hence h c(r)c(s)=B² exactly. This defeats only these two offsets and does not supply a counterexample to Sun's conjecture.

The [integer audit](../../../verification/pointwise-representability/session-a62e/product-norm/example.json) checks the finite example and the required divisibility for the symbolic one by modular exponentiation. The examples are separate from the general Lean statements.
