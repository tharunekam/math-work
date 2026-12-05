# Size of adaptive residue trees with weighted-capacity leaves

Fix a finite increasing list of primes. Each node of a decision tree selects one previously free prime p, using all choices made on its path, and has one child for each of the p residues. Each terminal node certifies impossibility by putting nonnegative weights on positions left after its fixed choices. The total weight T is positive and strictly exceeds the sum, over all remaining primes, of the heaviest residue-class weight for that prime. The choice of positions, their weights, and the next prime may all depend on the earlier residues.

**Finite bound.** Let m be the smallest integer such that the reciprocal sum after deleting the first m primes is strictly below one. Any such tree has at least the product of the first m primes as many leaves. This lower bound applies to every finite interval on which the specified kind of refutation succeeds.

For each free prime p, its p residue classes partition the weight, so the heaviest class carries at least T/p. The strict terminal inequality forces the free reciprocal sum below one. Deleting k primes removes at most the reciprocal sum of the first k primes, so every leaf fixes at least m distinct primes. The product of those fixed primes is at least the product of the first m.

Choose every prime's residue independently and uniformly. The decisions made on a particular root-to-leaf path specify exactly the fixed residues on that path. Its probability is the reciprocal of the product of those primes even when the tree chooses primes adaptively. The leaf probabilities add to one. Bounding each probability above by the reciprocal of the first-m product proves the leaf count.

**Asymptotic bound.** Start with all primes at most x, or all odd primes at most x after removing the parity symmetry. If L(x) is the number of leaves then

```
liminf (log L(x)) / x^(1/e) ≥ 1.
```

For large x let z be the last of the first m primes. The reciprocal sum over z < p ≤ x is below one and at least 1−1/z by the minimality of m. Also z tends to infinity. The prime harmonic estimate yields

```
log log x − log log z = 1 + O(1/(log z)^2 + 1/z).
```

First this gives log z ∼ (log x)/e. Substitution then yields log z = (log x)/e + O(1/log x), hence z = x^(1/e)(1+O(1/log x)). The logarithm of the finite product bound is θ(z), with a possible fixed subtraction log 2 in the odd-prime formulation. Since θ(z) = z(1+O(1/log z)), the asserted lower bound follows. The analytic estimates used here follow from Rosser and Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois Journal of Mathematics 6 (1962), Theorems 4 and 5, equations (3.14), (3.15), (3.17) and (3.18). [Primary source, p. 70](https://doi.org/10.1215/ijm/1255631807)

A sparse terminal weight gives a stronger finite test. With H positive-weight positions there are at most min(p,H) nonempty residue classes modulo p. Thus the reciprocal sum using 1/min(p,H) for each free p must also be strictly below one.

The theorem concerns the size of an explicit tree with a separate child for every residue and the stated terminal criterion. A certificate may exploit reflection, shared subproofs, or another terminal inequality. The argument makes no quantitative claim about the growth of the original Erdős covering function.
