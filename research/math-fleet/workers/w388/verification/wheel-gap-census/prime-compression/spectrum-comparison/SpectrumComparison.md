# Equality of the complete even-gap spectra through 23 primes

Let D(k) be the set of even distances between consecutive integers coprime to the product of the first k primes, allowing all integer translates. Let A(k) be the union of these even distances over positive moduli having at most k distinct prime divisors. Each element can use its own modulus and translate.

For 1 ≤ k ≤ 23, A(k) = D(k). At k = 24 these sets differ. This is a finite computational consequence of two published inputs and the exhaustive unrestricted endpoint checks in this directory. It gives no asymptotic estimate for the W388 target.

## Published inputs

Lajos Hajdu and N. Saradha determined in Theorem 1.2 that the largest gap over moduli with k distinct primes is the maximum for the k-th primorial through k = 23. At k = 24 they proved that 236 is attainable while the primorial maximum is 234. The same upper bound applies with at most k primes: a finite configuration can be embedded in any fixed larger prime count by adding fresh primes larger than the gap and selecting residues that miss both endpoints. In fact all already-covered interior positions remain covered. [Disproof of a conjecture of Jacobsthal](https://doi.org/10.1090/S0025-5718-2012-02581-6)

Mario Ziller's Table 1 records all missing even distances below the maximum for each of the first 44 primorials. Its rows through 23 leave thirteen unrestricted feasibility questions, listed in the accompanying JSON. Positive distances in D(k) belong to A(k) by definition. For cyclic and ordinary integer representations this includes the wrap-around distance 2. [On differences between consecutive numbers coprime to primorials](https://arxiv.org/pdf/2007.01808)

## Why the unrestricted check is finite

Put the two survivors at 0 and g. One prime p can cover a single residue r distinct from 0 and g modulo p. Each class contributes its intersection with positions 1 through g−1. The Chinese remainder theorem identifies such a family for distinct primes with a translate of the unit residues of their product. A prime greater than or equal to g covers at most one interior position. Conversely, any uncovered interior position can receive its own unused prime larger than g, because its residue differs from both endpoints. Thus the finite decision tree only needs primes less than g and their classes of size at least two. A class covering fewer than two currently uncovered positions can be replaced by a singleton with a fresh prime or discarded.

At each prime the program branches on every allowed multi-site class and an explicit skip. Suppose the current node has u uncovered positions and b remaining prime slots. Its required saving over using singletons is d=u−b. For each unprocessed prime let M(p) be the greatest currently available class size. The chosen primes together save at most the sum of their M(p)−1. Let L be the union of the currently available multi-site classes on uncovered sites. Any completion using j useful primes saves at most |L|−j. Consequently j ≤ min(b, number of useful primes, |L|−d). If this bound is nonpositive or the sum of the j largest possible savings is below d, pruning loses no witness. These are optimistic bounds; overlapping choices cannot lead to omitted covers.

All thirteen unrestricted decisions returned false. The initial calculation on 32-bit integer words (7 to 458,613 nodes per case) is recorded with each row in the JSON. Run `node unrestricted-spectrum.cjs` to reproduce the full decisions. The control cases require an attainable gap 22 and an unattainable gap 20 over at most six primes. The prior `spectrum.py` uses an independent integer-mask minimum-cost search on the smaller cases.

The comparison concerns even gaps. Odd moduli can of course have odd consecutive-unit distances, so the corresponding unqualified statement for all distances would be false. Both published computations are credited as inputs. The exhaustive unrestricted checks are recorded as computational evidence rather than a Lean kernel receipt.
