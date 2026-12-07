# Exact discriminators for every admissible signed base at two dyadic indices

For each of a=203 and a=563, take n=2^a. For every integer c with |c|≤n and c congruent to 3 or 5 modulo 8, the exact least modulus distinguishing the first n terms 2c^(k(k−1)/2) is

| a | exact D_c(2^a) |
|---|---|
| 203 | 4·2^203 + 27147 |
| 563 | 4·2^563 + 162015 |

Indeed, the two certificate pairs have p=4n−1+4j with j=6787 and 40504. In both cases p<6n−6. The independent integer implementations certify that p and (p−1)/2 are prime and exhibit explicit compositeness witnesses for at least one member of every preceding pair starting from 4n−1. The uniform composite exclusion and the fixed divisors in the parent directory then imply that D_c(n) is prime and equals exactly this first safe prime. This identifies the discriminator itself, for the whole range of signed bases at these n.

Unpack w865-safe-certificates.tar.gz and follow its README to reproduce both checks. Each of the two verifier outputs is also supplied beside the archive. They are arithmetic receipts for these two finite conclusions.
