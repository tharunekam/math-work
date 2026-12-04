# Global residue potentials for the prime-path bound

## Status and scope

This is an ordinary mathematical derivation and exact arithmetic experiment for the claimed exponent-seven descendant. The residue-potential rule is not yet proved in Lean. A numerical certificate produced using it therefore remains unverified, even though the underlying HighStrong proof, H potential, Mersenne tail, and Fermat compositeness rules have separate verified implementations.

The generic path-product argument is accepted upstream in `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean`; the search implementation is credited to the framework of @nocluetoday PR #52334. This note makes no novelty claim. It records a stronger, finite-checkable path weight and its exact hypotheses so that a subsequent Lean implementation can be reviewed independently.

## 1. The edge inequality in coefficient form

Let q and p be odd primes at least five, with q dividing p+1. Write

`p+1=mq`.

The quotient m is a positive even integer, hence m≥2. For a coefficient function alpha taking values in [0,1], set

`beta(q)=(q+1)/(q-alpha(q))`.

Its denominator is positive, and

`1+1/q ≤ beta(q) ≤ B(q)=(q+1)/(q-1)`.

The edge condition needed by the accepted path lemma is

`(1+1/q) beta(p) ≤ beta(q)`.

Substituting p=mq-1 shows that this follows exactly from

`alpha(q) ≥ (1+alpha(p))/m`.

All denominator comparisons here involve positive rational numbers. In particular,

`(1+1/q) beta(p)=(q+1)/(q-(1+alpha(p))/m)`.

This converts a bound for arbitrarily long prime paths into a finite collection of coefficient inequalities once alpha depends only on a small residue class.

## 2. A modulus-fifteen example

For a prime q≥7, its residue modulo fifteen belongs to the following table:

| Residue | alpha |
|---:|---:|
| 1 | 1 |
| 2 | 19/47 |
| 4 | 38/47 |
| 7 | 29/47 |
| 8 | 1/2 |
| 11 | 29/94 |
| 13 | 11/47 |
| 14 | 1/4 |

For m=2,4,6,8, put s=(m r-1) mod15. If s is not coprime to fifteen, p is divisible by three or five. Since p≥2q-1≥13, this contradicts primality. For every other transition, the exact table satisfies

`alpha[r] ≥ (1+alpha[s])/m`.

For m≥10, use beta(p)≤B(p). Then the edge is bounded by the coefficient 2/m≤1/5, and every entry in the table is at least 1/5. This covers every possible quotient.

The nontrivial tight cycle is

`alpha[2]=(1+alpha[7])/4`,
`alpha[7]=(1+alpha[13])/2`,
`alpha[13]=(1+alpha[2])/6`.

Solving it gives alpha[13]=11/47, alpha[7]=29/47, alpha[2]=19/47. The other entries follow from their tight transitions. The full finite inequality check is retained in the table-generation code; the tight-cycle explanation is not being substituted for checking all transitions.

## 3. A general finite table certificate

Take M to be 15, 105, 165, or 1155. Every prime divisor of M belongs to {3,5,7,11}. For each invertible residue r modulo M, choose a rational alpha[r] and an even cutoff K such that:

1. `2/K ≤ alpha[r] ≤ 1`.
2. For every even m with `2≤m<K`, if s=(m r-1) mod M is invertible, then `alpha[r] ≥ (1+alpha[s])/m`.

Define a first potential using the table when q is coprime to M and B(q) otherwise. If a prime q≥5 is coprime to M, then q≥7, because every listed M contains both three and five. Its prime successor p=mq-1 is at least thirteen. It is larger than every prime factor of M, so p is coprime to M. Thus the finite transition test applies for m<K, and the universal B bound applies for m≥K.

If q is not coprime to M, the first potential is B(q), so its edge follows from the ordinary B edge bound and the fact that the successor potential is at most B(p). This handles the small primes without an invalid inference that a number divisible by a small prime must be composite.

The implemented potential is the minimum of this first potential and the independently derived H/B potential: H(q)=2(q+1)/(2q-1) for q≡2 mod3, and B(q) otherwise. The minimum of two valid path potentials is again valid. Indeed, multiplying the minimum of the successor weights by the positive factor 1+1/q gives at most each corresponding parent bound. The base inequality `1+1/q≤beta(q)` is also preserved by taking the minimum.

Consequently the implemented potential is always at most B, and at most H on primes congruent to two modulo three. This statement is unconditional on the remaining three-budget; it differs from the earlier zero-budget mod-five estimate.

## 4. Producing rational supersolutions without numerical approximation

For the larger moduli the generator starts with alpha_0[r]=1 and uses the finite operator

`T(alpha)[r]=max(2/K, {(1+alpha[s])/m : 2≤m<K, m even, s=(mr-1) modM invertible})`.

The operator is monotone. Since T(alpha_0)≤alpha_0, induction gives

`alpha_(j+1)≤alpha_j`.

Therefore every finite iterate is already a supersolution:

`T(alpha_j)=alpha_(j+1)≤alpha_j`.

The implementation takes eight iterations with K=16 for M=105,165,1155. It uses Python `Fraction`, then independently rechecks every finite transition and tail guard. No floating-point computation or convergence claim is needed. The exact hand-specified M=15 table uses K=10.

Files are frozen as `generator/generate_residue_potentials.py` and `generator/residue_potentials.json`. The latter has SHA256 `6c4380fb1158ba397d7a7fab52eed0f29eadea6b9b19de2fab61b4003b610714` and contains 8,48,80,480 entries for the four moduli, totaling 10,979 bytes. These exact arithmetic checks are not a Lean receipt.

## 5. Using a residue-dependent potential safely in the search

The potential is not monotone across different residue classes. It must not be evaluated just at the first candidate. For an open-prime class r and a finite candidate window [L,V), the model takes the maximum of B(V) and beta(p) over all retained candidates with r dividing p+1. Every actual root below V appears in the candidate list; every actual root at least V has beta(p)≤B(p)≤B(V).

For a pure-three-bottom class, use H(V) as the large-root fallback and the maximum of beta over the retained finite candidates in that class. The number of factors is bounded by the remaining three-budget, reduced by one in the High/no-known-seed setting when the separately justified reserved-seed argument applies.

For pure-two bottoms, a finite-window product of beta(candidate) is multiplied by the already derived C4(V)=3(V+1)/(3V-5) remainder. Extra retained composite candidates have weight at least one, so retaining them is conservative. The model takes the minimum with the existing C4 first-root bound. All final cutoffs are checked by exact integer inequalities after quantization.

## 6. Completed-subtree measurements

All sixteen fixed input subtrees completed for every configuration. The three fixed modes contribute twelve subtrees; High contributes four subtrees whose initial state has one remaining factor-of-three slot and no known residue-matching seed. The common baseline has H, C4, the finite Mersenne window, window multiplier sixteen, and eight-bit upward cutoff quantization. High also removes the reserved pure-three factor.

| Modulus | Fixed-node total | High-node total | Combined |
|---:|---:|---:|---:|
| Disabled | 1197 | 357 | 1554 |
| 15 | 969 | 288 | 1257 |
| 105 | 936 | 263 | 1199 |
| 165 | 941 | 277 | 1218 |
| 1155 | 915 | 253 | 1168 |

The largest table reduces this sample by about 24.8% and was selected for a controlled full High run. These percentages do not estimate the complete search-tree size. The exact states, source hashes, times, and per-subtree counts are in `generator/residue_potential_comparison.json`.

The controlled run uses frozen `durable_sharp_v9_residue.py`, SHA256 `e95315e3f08cd3d5a9ccb9a284892d5e2b601b48edb4d35b684004fec7d9012f`. It does not enable the zero-budget mod-five rule or per-node resource-packing DP. Its output remains unverified until the global potential and its class envelope are formally integrated and every generated certificate chunk is checked.
