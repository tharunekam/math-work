# The entire quartic modulus at eight times a prime

Let ℓ be an odd prime, let u be one of 1, 2, 4, 8, and set k = uℓ and N = k⁴ + 1. Whenever N is composite, ℓ does not divide φ(N). Consequently every natural base a satisfies

\[
 a^{k^4}\equiv1\pmod N\quad\Longleftrightarrow\quad a^{u^4}\equiv1\pmod N .
\]

For u = 8 and a = 3 the **whole integer** N therefore divides 3⁴⁰⁹⁶ − 1. This also gives a size bound for the original parameter k < 3¹⁰²⁴ in this family. The previous largest-prime argument showed that a certain nontrivial divisor could be confined to that fixed integer. The new condition applies to every prime power of N at once.

## Excluding the prime from the totient

Assume first that ℓ³ > u⁴. The prime ℓ is coprime to N since N ≡ 1 modulo ℓ. If ℓ divided φ(N), the prime-power product formula for φ would give a prime p dividing N with ℓ dividing p−1. Such p is odd. Since k⁴ ≡ −1 modulo p, the order of k in the multiplicative group modulo p is 8. Thus both ℓ and 8 divide p−1. Since u divides 8 and ℓ is odd, k divides p−1.

As N is composite, p and N/p are both strictly greater than one. They are both 1 modulo k, because p and N are. The previously proved shifted-factor bound now gives ℓ⁷ ≤ k⁴, equivalently ℓ³ ≤ u⁴, a contradiction. This argument applies as soon as *one* prime p has ℓ dividing p−1. [Shifted-factor bound and Vieta descent](../../research/vieta-largest-prime.md)

The seven cases with ℓ³ ≤ u⁴ are in the arithmetic receipt. The composite ones are 20,737 = 89·233, 2,560,001 = 769·3329, and 116,985,857 = 17·1657·4153. Their associated primes ℓ are 3, 5 and 13, respectively, each coprime to the actual totient. The other four moduli are prime. The assumption that ℓ is odd matters. For example u = 4 and ℓ = 2 give the composite N = 4097 with even totient.

For gcd(a,N)=1 let d be the order of a modulo N. Then d divides φ(N), hence gcd(d,ℓ)=1 and d divides u⁴ℓ⁴ exactly when d divides u⁴. If a is not a unit, neither positive power in the equivalence can be 1. This proves the claim for all bases, with no squarefreeness hypothesis on N.

## Divisors with base-three order dividing 256

In fact the following finite result holds for every positive integer k, unrestricted by the parameterization above. Among divisors of 3²⁵⁶ − 1 of the form k⁴ + 1, exactly nine parameters occur:

    1, 2, 3, 4, 9, 81, 6561, 43046721, 1853020188851841.

Only k = 1, 2, 4 satisfy the original Fermat congruence. Their moduli 2, 17 and 257 are prime. Thus every composite base-3 quartic witness whose multiplicative order is a power of two has order at least 512. For k = 8ℓ its only remaining orders are 512, 1024, 2048 and 4096.

To verify the list, every odd prime factor of k⁴ + 1 is 1 modulo 8. For odd k the exact power of 2 in k⁴ + 1 is 2, and for even k the number is odd. A certified complete factorization of 3²⁵⁶ − 1 contains eleven distinct eligible odd primes, all to the first power. The verifier checks the input factorization and recursively verifies its primality certificates. It enumerates each of the 4096 allowed products, applies an exact integer fourth-root test, and repeats the original modular exponentiation at every hit. No lower bound on k is used. [Certificate input](../four-ell-prime-data.json) · [Verifier](check.py) · [Exact arithmetic receipt](replay.json)

To reproduce from this directory run `python3 check.py`. Determining which divisors of the three additional cyclotomic factors of 3⁴⁰⁹⁶ − 1 occur at 8ℓ remains open here, as does the full existence problem for unrestricted k.

## Extension through order 1024

A further complete prime-certificate and divisor calculation excludes every positive multiple of eight whose fourth power plus one divides 3¹⁰²⁴ − 1. Its 2,097,152 eligible odd divisors include 255 congruent to 1 and 258 congruent to 4097 modulo 65536. None is a positive multiple of eight raised to the fourth power plus one. A Fermat pass of order 512 or 1024 needs 8 ∣ k, so this rules out these two orders for every k. For k = 8ℓ with ℓ an odd prime the only remaining possible orders are precisely the candidates 2048 and 4096. [Independent replay](cunningham-1024/replay.py) · [Receipt](cunningham-1024/receipt.json)

## A witness yields a factor of a specific composite integer

A positive multiple of eight with k⁴ + 1 dividing 3⁴⁰⁹⁶ − 1 must split one of the explicitly identified 466- and 963-digit composite cofactors by taking its gcd with the modulus. In the order-2048 case the 466-digit cofactor alone must split. The exhaustive paired-residue verification keeps each cofactor whole or omits it, accounts for 268,435,456 block products, and tests all 65,536 surviving fourth-power candidates. The partially factored layers leave proper subfactors open. [Proof and cofactors](cunningham-4096/README.md) · [Exact receipt](cunningham-4096/receipt.json)
