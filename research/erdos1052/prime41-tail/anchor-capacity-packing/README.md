# Joint anchor packing and two-step supplier-chain bounds

Under the repeated-41 H2 hypotheses and the previously proved/refined support alternatives, we obtain four additional necessary implications:

* 26407, 131071, 166783 in the ordinary support force 524287.
* 26407, 131071, 262111, 524287 force 524221 and 671743 (separately).
* The latter six primes together force 4194271.

These are conditional mathematical helper results, not a registered solution or a uniform upper bound on the binary exponent.

## Argument

Extend the ten known primes K0 by the specified assumed primes to form K. Let V be the remaining ordinary support. Every member of V exceeds 18128. Supplier uniqueness holds because every ordinary prime occurs once on the right of the exact unitary balance. Five is supplied by the binary factor. Hence an anchor in K that already divides some known successor (or is five) cannot divide any new successor. The available anchor set A consists exactly of the others. All its members exceed 512 in the four cases. The code checks these facts, primality of the named primes, and that K itself has no conflicting suppliers.

As in [the earlier forest proof](../exclusive-alternative.md), for each p in V with an outside child choose one q in V dividing p+1. The choice is injective by ordinary supplier uniqueness, and q<p. Consequently the selected edges form disjoint chains, each ending at a leaf with no outside child. They cover V. In ascending order from a leaf q, successive vertices are p=kq-1 with even k>=2 and p-1>=k(q-1). Thus the reciprocal cost of any entire chain starting at q is at most 2/(q-1).

For k<=512 the only possible prime divisors of k are 2 and 41: all other unsupplied anchors and all outside ordinary primes exceed 512, and saturated anchors cannot divide another successor. The verifier checks the full list of twelve even multipliers. For larger k the next vertex is at least 514(q-1)+1, so its whole remaining chain has cost at most 2/(514(q-1)). For the twelve small multipliers, omit only candidates known present in K (not outside), assumed absent, with an explicit small proper divisor, or whose Euler product together with K and the earlier chain vertices already reaches 2. A retained candidate need not actually be prime. Recursing two steps and then using the unrestricted geometric estimate bounds each chain even if the actual chain is longer. All costs are upward-rounded in units of 10^-12; the code cross-checks the recursive evaluation against its unrolled form.

Every leaf has q+1=2^a 41^b t, a>=1, b>=0, with t the product of a subset of A. Distinct leaves use disjoint anchor subsets, because each anchor can divide at most one successor. Enumerate the finite rectangle a<=32, b<6, safely omitting the same forbidden integers and explicit composite witnesses. Outside this rectangle the cost of one leaf chain is at most 4/(2^a 41^b t), since q>18128. For the empty subset sum all these geometric tail terms (allowing overlap); for each nonempty subset use the maximum of the rectangle bound and the single-leaf tail bound, since that subset is used at most once. The total nonempty-subset charge is the maximum weight of a disjoint family, evaluated by two exact algorithms (mask packing recursion and iterative 0/1 knapsack). We do not assume every anchor must actually be used by a leaf.

Write R=product((p+1)/p,p in K) and E for the outside product. The exact unitary balance gives E=2/(R(1+2^-a)(1+41^-e)); the two special powers are at least 2^64. The elementary product inequality (1-sum_{q in V}1/(q-1))E<=1 yields a necessary reciprocal mass at least L=1-R(1+2^-64)^2/2. Each computed upper bound is strictly smaller than L under the corresponding absence assumption.

| Assumed absent | Upper mass (10^-12) | Floor of necessary mass (10^-12) |
|---|---:|---:|
| 524287 on the 166783 arm | 3520009 | 3666804 |
| 524221 on the 262111/524287 arm | 3119325 | 3940079 |
| 671743 on the same arm | 3538009 | 3940079 |
| 4194271 after both previous forced primes | 465799 | 543833 |

The new forced primes constrain the infinite continuation of the 26407 arm. The 53791 arm and uniform upper bound remain open. The verifier is exact integer/rational arithmetic, not a Lean kernel check. The two evaluations of the chain bound share the same successor enumeration. The two packing recurrences implement the same finite optimization. No registered submission is implied.

Run: python certificate.py > stdout.txt. See receipt.json for executed source and stream hashes.
