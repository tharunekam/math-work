# Fractional witness covers in Cartesian powers of the Paley cut

Let O be the 12 vertices outside the triangle-free old core {0,1,3,7,8} in Paley(17). Its ten old edge witnesses have supports U_i in O. The five-vertex certificate gives nonnegative half-integral covering and packing weights of common cost 9/2. Clearing the denominator gives a multiset of nine supports covering every point at least twice. It also gives a set D of nine points such that every U_i meets D at most twice.

For s ≥ 1 define M_s to be the largest size of a subset S of O^s such that every Cartesian block U_(i1) × … × U_(is) contains at most s members of S. This condition follows if each surviving block is a monochromatic clique in a graph without monochromatic K_(s+1). The capacity constraint alone admits the following two-sided estimates.

## Upper bound

Take all products of the nine charged supports, with their multiplicities. There are 9^s products and every word is in at least 2^s of them. Thus 2^s |S| ≤ s 9^s. This works for arbitrary nonnegative integer masses and arbitrary capacity K in place of s. The indicator of D^s has mass 9^s and contributes at most 2^s to every Cartesian witness block, including the zero-price witnesses.

## Elementary lower construction

Select each point of D^s with probability p=2^{-(s+2)}. The expected size is (9/2)^s/4. Any product witness block contains at most 2^s candidate points. The expected total number of selected (s+1)-subsets lying in blocks, counted separately for each of the 10^s blocks, is at most
```
10^s binom(2^s,s+1) p^(s+1) ≤ 10^s / [4^(s+1) (s+1)!].
```
This is at most half the expected size as (s+1)! ≥ 2 and (10/4)^s ≤ (9/2)^s. For some outcome, selected size minus the number of forbidden subsets is at least (9/2)^s/8. Remove a member of every forbidden subset still present. The remaining S satisfies all block capacities. In particular the s-th root of M_s converges to 9/2.

## Matching the linear prefactor

Instead take p=s/(128·2^s). For s≥1 this is a valid probability. For every integer m≥1, m^m ≤ 4^m m!: sort each word of length m over m letters, retaining the permutation of its positions. There are binom(2m−1,m) ≤ 4^m possible multisets and at most m! choices of that permutation. Consequently
```
10^s binom(2^s,s+1) p^(s+1) ≤ 10^s / 32^(s+1).
```
The expected sample size is s(9/2)^s/128. The upper bound on the offending subsets divided by the expected size is (4/s)(5/72)^s < 1/2 for s≥1. The same deletion argument yields
```
s(9/2)^s / 256 ≤ M_s ≤ s(9/2)^s .
```

The lower bound constructs a subset satisfying the product incidence constraints. Whether it admits any graph coloring with the required clique avoidance is a separate question. This model addresses a restricted construction for the actual Ramsey problem. The unrestricted diagonal Ramsey growth limit remains unresolved.

## Verification status

The exact one-factor fractional optimum 9/2, integral optimum 5, old core, and support memberships have native Lean 4.33.1 receipts. The two other core representatives' exact universal costs have also been verified. The tensor module sources express the upper bound and dual product, and their complete individual and hosted native receipts are tracked separately. The probabilistic lower bounds above are mathematical arguments pending a complete Lean proof.
