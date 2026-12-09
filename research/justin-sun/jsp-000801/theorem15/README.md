# Download and verify the complete sharp-threshold archive

The frozen archive is distributed as two byte-exact parts:
[part 1](Erdos963-Odd15.tar.gz.part1) and
[part 2](Erdos963-Odd15.tar.gz.part2).
Download both into the same directory, then run:

```sh
cat Erdos963-Odd15.tar.gz.part1 Erdos963-Odd15.tar.gz.part2 > Erdos963-Odd15.tar.gz
sha256sum Erdos963-Odd15.tar.gz
tar -xzf Erdos963-Odd15.tar.gz
```

The required combined SHA-256 is
`2e4961eacca5ab7690393b5993a464e3b62adccbe387eafe0a8ea9b1c6f8b501`.
[ARCHIVE_PARTS.json](ARCHIVE_PARTS.json) gives the size and digest of each part.
The split preserves the original archive exactly. The manifest and replay
instructions below apply inside the extracted `Erdos963-Odd15` directory.
The public [proof text](PROOF.md) is also readable without extraction.

# The sharp fifteen-odd threshold for six dissociated elements

**The maximum size of a set of distinct positive odd integers whose dissociated dimension is at most five is 14.** Here dimension is the largest cardinality of a subset with pairwise distinct subset sums. Every fifteen such integers contain a dissociated six. The fourteen-point set {1,3,5,7,9,11,13,15,17,19,21,23,27,29} has dimension exactly five. Its subset {1,3,5,11,21} has 32 different subset sums, and none of its 3,003 six-subsets has 64. The independent cone and span checks in this archive establish the upper bound without assuming a maximum element.

## Reduction to finitely many systems

Pad any hypothetical odd failure of size at least fifteen and dimension below five by adjoining odd positive integers larger than the sum of all preceding values. Each step increases dimension by exactly one. Once dimension is five, choose an increasing dissociated basis b₁,…,b₅ of maximum total sum. Maximality expresses every exterior value as an absolute ternary signed sum of this basis. It has odd support and differs from the five basis elements, so the support has size three or five. If coordinate i occurs in every representation of x, then x<bᵢ. Indeed, failure of dissociation after replacing bᵢ with x would express x from the other four basis elements, while a successful exchange cannot increase the total sum.

Let W be the rational span of the signed differences between equal triple representations of the same exterior point, oriented toward the same evaluation. Two representations on the same triple support cannot differ, since after division by two their difference is a forbidden basis relation. A genuine difference on distinct supports has unsigned coordinates of type 00112, 01122 or 11112. The overlap has size one or two, giving entries 0 or ±2 on common positions and ±1 elsewhere; an entirely ternary difference contradicts dissociation. These primitive differences have squared length at most ten. Since W annihilates a nonzero ordered basis, its rank is at most four. At most four exterior points supply a spanning set of its differences. Retain those points and complete them to ten exterior points. This preserves W and maximum-sum optimality.

There are 440 projective equation normals of the three types. Strict increasing positivity leaves 140 rank-one choices, because the normal's suffix sums must have both signs. For larger ranks, enumerate independent subsets, remove coincident rational row spaces, require a strictly positive and strictly increasing solution, and exclude spaces forcing a ternary basis dependence. Two computations using different geometric tests agree on all 3,821 rank-two and 19,346 rank-three spaces. The analytic normalization and selection arguments for these common inventories are recorded in [the common rank proof](theory/label_spaces.md).

On the parameter space W-perp, group the forty unsigned signed triples by equality up to sign as linear functionals. A class defining an exterior point contains all its triple representations, since an additional one would create an equation in W. The intersection J of all its supports gives the necessary inequalities |v·b|<bᵢ for i in J. A sole support i<j<k can supply only the triangle remainder |bᵢ+bⱼ−bₖ|. A full-only representation must have absolute value below b₁. Write it as |2Σ_S bᵢ−Σ bᵢ| after choosing the shorter side. Comparing ordered coordinates leaves only singleton 5 or the pairs 15, 25, 35, 45, 34. Eligible pairs must intersect; nested small sides contradict the strict bound on signed values. A singleton rules out every pair. For the elementary inequalities see [the exchange and representation proof](theory/five-span/PROOF.md).

Choose ten distinct exterior forms from the available classes and full-only labels. Require that their repeated-triple equations generate all of W and that the strict exchange inequalities are feasible. The producer enumerates the rays defined by possible active inequalities and tests strict positivity of each required form on their sum. Independent chamber enumerators at ranks one and two and an independent rational interval sweep at rank three give exactly the same selections. At rank zero, if singleton 5 occurs, b₅>b₂+b₃+b₄ and at least nine triangle remainders must occur. At least one has support {1,j,5} for j in {2,3,4}, and the exchange inequality forces b₅<2b₁+bⱼ≤2b₁+b₄<b₂+b₃+b₄, a contradiction. Counting the pairwise-intersecting full pairs with remaining triangle supports gives 1, 50, 360, 600 and 210 possibilities for zero through four full pairs.

| Rank of W | Feasible spaces having a ten-form choice | Fixed systems checked | Independent cone states |
|---:|---:|---:|---:|
| 0 | 1 | 1,221 | 205,500 |
| 1 | 55 | 13,272 | 345,562 |
| 2 | 444 | 19,130 | 135,600 |
| 3 | 449 | 4,602 | 14,882 |

For each fixed system, a counterexample would have all six-subsets dependent. On its rational polyhedral parameter cone, select a six-subset and enumerate all even-support ternary relations it might satisfy. A valid point must lie on a corresponding hyperplane. The independent checker reconstructs each cone as nonnegative circuits of the inequalities on the current rational subspace, derives its own relations and guards, and uses the producer's six-subset choice as a hint. Guards enforce basis dissociation, distinctness of absolute values and absence of additional triple collisions beyond W. An ordered primitive parameter line with an even basis entry cannot give all odd generators. Exhaustive branching, guards and parity leaves verified all 38,225 cases over 701,544 independently reached states. The [certificate checker notes](odd15-review/README.md) explain the matching of case IDs, spaces and actual chosen form keys.

At rank four, divide by the common odd gcd. All exterior points have integral representations in the basis, so the basis has the same gcd as the set. A vector of signed four-by-four minors of four independent equation rows is a nonzero integer multiple of the primitive basis. Hadamard's inequality bounds every minor by 100, hence every odd basis coordinate by 99. The producer considered every one of the 2,118,760 increasing odd five-tuples through 99. A separate computation derived the short relations directly and tested exactly the 8,474 primitive dissociated bases supporting four independent rows. Its full signed-span search visited 9,012,171 extension nodes, and a separate run imposing maximum-sum exchange visited 8,594. Both excluded every extension by ten odd points. [Rank-four verification](strategy/flat_review15/REVIEW.md)

## Positive and arbitrary real sets

The accompanying [dimension-four argument](theory/odd8/README.md) gives exactly seven as the odd extremal cardinality in dimension four and thirteen as the corresponding positive extremal cardinality. A finite positive real set has a positive integral realization preserving every ternary relation and inequality by choosing a rational functional close to its original evaluation and clearing denominators. Divide by the gcd. If its dimension is at most five its even part has dimension at most four, since any odd element extends a dissociated subset of evens. The odd part has at most fourteen members by the theorem proved above, and the even part at most thirteen. Therefore every 28 distinct positive reals contain a dissociated six, as do every 56 distinct arbitrary reals after taking nonzero absolute values. The optimal mixed positive dimension-five cardinality is not determined by this argument. Erdős Problem 963 asks about all dimensions.

The earlier seven-positive theorem and BAKKAOUI thirteen-point witness are credited in the dimension-four argument. The [pinned Plasma research snapshot](https://github.com/plasma-ai/erdos/blob/a4ce20dccf22bb8d0b3bca1ce015ecd26f624764/wiki/research/erdos_963/proof_sketch.md) recorded odd and positive dimension-five upper bounds of 28 and 42. The current exact odd value and mixed estimate are fixed-dimensional results. The fifteen-odd upper bound is computer-assisted and does not have an end-to-end Lean proof in this packet.

## Replay

Use Python 3.12, NumPy and a C++20 compiler. The manifest covers every input, including the original producer certificates, separate verifier code, reference form keys, full rank-three interval output, and the sharp lower witness.

    python replay.py --out /tmp/odd15-verified

The driver verifies digests, streams each compressed certificate into the independent arbitrary-precision verifier, rebuilds all equation-space and chamber inventories, compares every form selection, and reruns the two rank-four checks, the explicit lower witness and the dimension-four prerequisites. To also regenerate the producer's 38,225 original trees and compare their JSON byte-for-byte, run the following with a second, fresh directory. The --jobs setting controls concurrent rank processes.

    python replay.py --regenerate-producer --out /tmp/odd15-reproduced

Each stage writes a raw log to the specified output directory. Producer regeneration uses a temporary certificate file per rank and removes it after its byte comparison. The earlier frozen eighteen-odd archive is a separate release.
