# Two independent obstructions to increasing a \(B_3\) set

Let eight distinct labels of a finite integer \(B_3\) set \(A\) satisfy
\[
 a_0+a_1+a_2+a_3=a_4+a_5+a_6+a_7,
 \qquad r=(1,1,1,1,-1,-1,-1,-1).
\]
All triple sums here allow repeated summands. One of the following outcomes can be found using the finite list of exchanges supplied with this proof.

* Four of the eight labels can be replaced by five distinct integer sites in their original interval of minimum and maximum, preserving the \(B_3\) property of the entire set.
* There are two actual balanced identities \(v_1,v_2\) on \(A\), each with four, five, or six terms per side after cancellation. Each uses at most five labels outside the original eight. The **three** restrictions \(r,v_1|_{\{a_i\}},v_2|_{\{a_i\}}\) are linearly independent over \(\mathbb Q\).

In particular, every eight-distinct-label four-sum equality in an interval maximum has the second property. The number of such seed equalities in a large subset of a dense maximum is estimated in *SeedCoverage.md*. The two identities can come from different exchanges and can use different outside labels.

## Interval exchanges

Sort the four labels of each side, naming the side of the least label first. The side-membership word of the eight sorted labels is one of 21 possibilities. The signed sum equals minus the sum of the seven positive consecutive gaps weighted by the prefix imbalances. Hence imbalances of both signs must occur. Enumerating words with four of each sign, beginning on the first side, and meeting this condition gives the 21 words.

The certificate file lists several exchanges for each word. Each retains four seed labels and inserts five sites \(a_i+a_j-a_k\) where \(a_k\) lies strictly between \(a_i\) and \(a_j\). Such a site is inside the old interval, outside \(A\), and distinct from every other listed site of the exchange by uniqueness of proper signed representations in a \(B_3\) set. All external labels of \(A\) are retained.

The verifier interprets each template first in the free group on eight symbols modulo the single relation \(r\). Its nine labels have 165 distinct triple sums. Each pair difference in a template has a representative with at most two old terms per side. A pair involving one additional old label also satisfies this bound. Consequently any actual colliding pair of triples in the exchanged set yields an identity with a representative of order at most six by pairing and expanding the terms. At most five outside occurrences are needed, since at least one position contains a new label.

## Enumerating possible directions of an obstruction

Work in \(V=\mathbb Q^8/\mathbb Qr\). An actual collision gives a nonzero vector of \(V\) after restriction to the seed. Indeed, if this restriction were a multiple of \(r\), the outside terms alone would form a balanced identity with at most three terms per side. The original \(B_3\) property forces those outside terms to cancel. This would leave a collision between at most three core terms per side in the free group modulo \(r\), contrary to the 165-sum test after padding.

For each template the verifier computes a finite *superset* of the projective directions that an actual collision can give in \(V\).

1. Cancel the common entries of the colliding triples. Their common remaining size is at most three. Enumerate the two disjoint multisets of core-template symbols still present, each of size at most three. At least one symbol was inserted. The replay allows every remaining slot up to size three on either side to be an unknown outside label. This gives an upper bound \(t\) on the number of outside positions, also covering shorter collisions. Distinctness within one side is unnecessary.
2. Expand the core difference into an integer vector \(u\). If \(t>0\), a representative of the complete relation has total absolute coefficient sum at most
   \[
      \min_{j\in\mathbb Z}\|u+jr\|_1+t .
   \]
   If this is at most six, the relation is impossible by \(B_3\). If \(t=0\), first remove one coordinate by adding a multiple of \(r\), then divide all remaining coordinates by their greatest common divisor. An actual integer equality would also hold for this primitive vector. Apply the same short-relation exclusion to it. The check discards the zero class throughout.
3. In either case retain the primitive projective direction of \(u\) in \(V\), identifying opposite signs. The minimum above is finite to compute: \(\|u+jr\|_1=\sum_i|r_i u_i+j|\), whose integer minimum is attained at a median. The independent verifier tests the whole interval from the least to the greatest of those eight coordinates.

For each of the 21 orders, the intersection of the resulting direction sets across the supplied templates is empty. Thus if all templates fail, their actual collisions cannot all give the same projective direction. Picking two different directions gives two identities independent modulo \(r\) even **after restriction to the eight labels**. Changing representatives by multiples of \(r\) to attain order at most six preserves these directions. No nonzero balanced identity of order at most three is possible in the original set.

## Replaying the finite certificate

The files are in the same directory.

    python3 -I verify_seed_core_rays.py seed-rank-certificates.json

The manifest contains 290 templates across the 21 words. Marks 0 through 7 are the old basis labels. Number the first 48 sites by choosing two positive indices from one side in lexicographic order and then a negative index from the other side, taking the first side before the second. The remaining sites follow in lexicographic order of the two distinct positive indices and then the third index, omitting the first 48. The verifier checks the marks, sites, interval order, triple sums and pair distances before intersecting directions. This is an exact finite computation accompanying the written proof. A full Lean formalization of the direction intersection and its transfer to arbitrary realizations is still outstanding.

The unresolved bound would require controlling the sets in the second alternative at cubic density above one. The rank statement by itself gives no upper estimate for their size.

## Constructive procedure

From the worker directory run `python3 -I turnpike/augment_or_certify.py` with a JSON object on standard input. Its fields are the list of old integer labels and the two lists of four seed labels. For example,

    {"labels":[69,103,190,208,309,597,689,713,783,1036,1132],"left":[69,103,597,1132],"right":[190,309,689,713]}

The procedure returns two order-four identities with common sums 2402 and 2266. Their seed directions are independent modulo the original equality. This example verifies the obstruction output without assuming that its input has maximum cardinality in its interval.

For an increasing-cardinality example, take seven labels \(64^i\), \(0\le i<7\), and an eighth equal to the sum of the first four minus the sum of the next three. Use the first four labels and the remaining four as the two sides. The procedure returns nine labels in the same interval, and their 165 unordered triple sums with repetitions are distinct.
