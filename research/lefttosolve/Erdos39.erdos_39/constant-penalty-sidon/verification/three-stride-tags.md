# Three arithmetic progressions for all hard rows

Give the three height colors the steps 1, M and M+1. The tag of label p is the step times p mod M, where the remainder is taken before multiplication. Two different steps encode both residues uniquely in the ordinary integer sum. For steps 1 and M, or 1 and M+1, take the remainder by the larger step. For M and M+1, the sum has the form s+M(r+s), so reduction modulo M recovers s and cancellation recovers r.

Every tag lies between 0 and M²−1. The common radix 2M²−1 therefore recovers the original word sum and the full tag sum from every repeated augmented sum. All positive-deficit rows have different height colors. This proves separate congruence for both label pairs at all hard rows, with the complete original cohorts and no restrictions on the parity or primality of M. Application to multiplying coordinate block moduli still requires coprimality with those blocks.

Any mixed pair encoding that recovers two arbitrary residues in [0,M) has at least M² possible pair sums. The radix above is smaller than twice this information bound. Relative to the earlier four-color moment radix 4M(4M+1), this reduces the word expansion by more than a factor of eight.

Exact replay checked every mixed pair and all six ordered choices of distinct colors for M=1,...,128, giving 4,243,584 successful decodings. It also checked all 106,762 hard volume pairs through X=4,096 and all fifteen physical mixed-radix prime schedules. At modulus four, all 422 labels remained and 1,740 nontrivial original ordered collisions survived the new tags. Every surviving one of the 172 mixed-color tuples had equal respective residues.
