# At least 61 prime divisors in the exceptional 10321 rank-six case

The exceptional branch in this statement includes the assumptions 7933 ∤ n and 8191 ∤ n. The 103 initial profiles in global/RankSixException.md were generated above 8191 using precisely these two exclusions. Having the six specified repeated prime factors alone does not establish this seed coverage. The branch bounds pass unchanged to every configuration satisfying the exclusions or directly certified to enter one of those profiles.

Work in the registered 13313/39937 hypotheses, and assume the exceptional classification in which exactly the six odd primes 13313,39937,F,P,r,10321 repeat. The rank-six result at d75d8ec3b48bd8700021ac52c48c7d6fad319939 gives ω(n)≥59, and the original parity result makes ω(n) odd. We exclude equality at 59. This packet records an exact mathematical deduction and executable finite certificates. A full Lean binding of the forest enumeration to the registered telescope remains open.

## Completing the 32-node pool

The earlier rank-six walk gives 32 additional simple primes in addition to 3,5,7,19,31,223,607. Each path uses the previous 123-element finite pool except potentially its last entry, which could be jr−1 with j=4,16,64 and jr−1<2^50. Every admissible r divides C=(2^3328+1)/((2^256+1)·13313·39937), satisfies r>2^43, and is congruent to 13313 modulo 39936. The lower bound on r comes from the published 43-bit exhaustive survey; it is stronger than the earlier kernel-certified 24-bit survey.

For each j parameterize r=39936k+13313 and enumerate all r in (2^43,2^50/j]. Partition each range into adjacent integer intervals. A segmented sieve excludes either r or jr−1 divisible by a prime p≤50000, using the two linear residue classes of k. For p dividing 39936 both constant terms are nonzero modulo p. Both candidates exceed the sieve bound, hence sieving never removes a prime pair. All operations on candidate integers are exact below 2^53. Test C mod r directly by BigInt division for every surviving k, irrespective of primality. Across the three multipliers the ranges contain 8,589,934,592 parameter values counted with multiplicity and 218,101,034 survive the sieve. No survivor divides C. Thus all symbolic tails are impossible, and the known 123-element pool covers every selected low prime.

The completed walk recovers 18,037 ordinary 32-node selections plus 109 allowed known last entries on 18 terminal 31-node paths. For each selection adjoin the seven core primes to obtain L. With V=sum over p in L of v₂(p+1) and H=bitlength(product over p in L of p), the jointly computed maximum of V+H is 1011. The separate maxima are V=247 and H=769. The supplied receipt includes a maximizing row. The scoring replay instruments the original walk to retain previously counted rows without changing the search decisions.

## Excluding 59

There are six repeated odd bases, the binary prime, seven core simples, 32 additional low simples, eleven ordinary high simples from the prior source proof, and two more high simples from the fixed layers A and B. Their total is exactly 59. Both additional high simples avoid the entire low pool by the augmented Lucas certificate at 511e49a178f75c2983a1d9d4550b05229e7ab46d. They are simple in the stated classification and distinct from the old high slots by uniqueness of suppliers.

At equality all prime contributions to a+1 are accounted for. The six cubic-or-higher or squared repeats have even exponent, giving six units; the eight fixed and variable primary slots give at most eight further units. The three remaining ordinary high slots, one per variable layer F,P,10321, cost altogether at most H−1+22+26+23 = H+70 by the established uniform successor bounds and pairwise disjoint low cofactors. An ordinary layer with two direct primaries costs one in its second slot, covered by the same bound. The two new high simples cost at most 438+490 by the fixed second-generation lemma at 9c9c3a80ba62c22e7582af963da31350727e1899. Therefore

    a+1 ≤ 1011 + 14 − 1 + 22 + 26 + 23 + 438 + 490 = 2023.

The registered assumptions require a+1≥3329. Hence ω(n) differs from 59, so ω(n)≥61 in this exceptional rank-six case.

Reproduce the two independent pieces with `node replay-rank-six-symbolic-pairs.cjs` and `node replay-rank-six-32-node-weights.cjs`. The first performs the full 218-million-divisor calculation. The second takes a few seconds and reuses the archived original rank-six walk. No change to the pending upstream four-primary reduction is part of this packet.
