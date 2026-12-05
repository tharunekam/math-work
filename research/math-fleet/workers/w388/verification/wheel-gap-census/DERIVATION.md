# Exact single-prime lifting of a finite wheel

Let P ≥ 1 and let q be a prime that does not divide P. Write its positive reduced residues in increasing order, starting at a₀ = 1, and extend the order periodically by aᵢ₊ₘ = aᵢ + P, where m = φ(P). Set gᵢ = aᵢ₊₁ − aᵢ, with indices taken cyclically for the gap sequence. This convention also gives the one-gap wheel [1] at P = 1. The following computes the entire gap histogram for Pq, including coincident closures. It is a finite refinement for the W388 investigation of Erdős 687(i). The required asymptotic growth remains open.

## Histogram rule

For each i, emit q − 1 copies of gᵢ if q divides gᵢ, and q − 2 copies otherwise. In addition, for each i with q ∤ gᵢ, find the first j strictly after i in the unrolled cyclic order with q ∤ gⱼ. Emit one gap of length gᵢ + ⋯ + gⱼ. Such j exists because the sum of one period of gaps is P. If precisely one gap is nondivisible, j = i + m and that boundary gap occurs at both ends of the sum.

To prove the rule, inspect the q translates of the P-wheel inside one Pq period. The shifts kP for 0 ≤ k < q occupy the q distinct residues modulo q. A gap with no deletion between its ends survives unless aᵢ + kP or aᵢ₊₁ + kP is zero modulo q. Those two forbidden shifts coincide exactly when q divides gᵢ. This gives the stated unjoined multiplicities.

A gap containing at least one deleted old residue starts at aᵢ + kP and ends at aⱼ₊₁ + kP, with all the intervening old residues aᵢ₊₁ + kP through aⱼ + kP divisible by q. They must share a single unshifted residue class, so q divides every interior gap gᵢ₊₁ through gⱼ₋₁. The two endpoints survive exactly when q ∤ gᵢ and q ∤ gⱼ. Conversely these three conditions pick precisely the stated next j and exactly one translated start, namely the unique k with aᵢ₊₁ + kP ≡ 0 mod q. This also proves that every emitted joined gap has been counted once. Wraparound is handled by the unrolled order.

There is one joined gap for each nondivisible old gap. In the joined sums, each nondivisible old gap appears twice and each divisible old gap once. Adding the unjoined terms gives exactly (q − 1)m new gaps of total length qP. Every old gap belongs to a joined sum, so the longest gap is the maximum of these sums. If q divides no old gap, that maximum is exactly the largest adjacent pair sum gᵢ + gᵢ₊₁. For P even and q odd it suffices that the old maximum be strictly less than 2q, since every old gap is then even.

## Direct finite checks

Run `node wheel-census.mjs`. The program compares every multiplicity with an independent sieve of multiples on the entire new modulus and checks every integer in a maximum witness interval. Its old wheels are computed using gcd. It exhausts 187 extensions q ∤ P of squarefree subsets of {2, 3, 5, 7, 11, 13} with P ≤ 5000. In 58 of these transitions the new wheel contains a gap in which two or more consecutive old residues were removed.

| New prime q | New modulus | Reduced residues | Maximum gap |
| ---: | ---: | ---: | ---: |
| 2 | 2 | 1 | 2 |
| 3 | 6 | 2 | 4 |
| 5 | 30 | 8 | 6 |
| 7 | 210 | 48 | 10 |
| 11 | 2310 | 480 | 14 |
| 13 | 30030 | 5760 | 22 |
| 17 | 510510 | 92160 | 26 |
| 19 | 9699690 | 1658880 | 34 |

A concrete order-sensitive example is P = 70, q = 3. The old reduced residues 1, 3, 9, 11 have gaps 2, 6, 2. The new prime removes both 3 and 9. The resulting gap from 1 to 11 exceeds the largest adjacent pair sum in the old wheel, which is 8. This example uses primes adjoined out of size order. The accompanying census distinguishes this example from the successive primorial computations.

The classical construction by adjoining a prime and closing the old gaps at its multiples appears in Holt and Rudd, *Eratosthenes sieve and the gaps between primes* ([arXiv:1408.6002](https://arxiv.org/abs/1408.6002)). The proof here gives the precise multiplicities for any one fixed finite wheel and records when adjacent deletions share a closure. A growth estimate on the largest such cyclic sums along the sequence of primorials is still needed for an asymptotic conclusion. The finite computations and counting argument do not supply it.
