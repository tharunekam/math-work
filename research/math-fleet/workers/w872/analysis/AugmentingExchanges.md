# Augmenting exchanges at a four-term identity

Suppose an integer \(B_3\) set \(A\) contains eight distinct labels with one specified equality
\[
 e_0+e_1+e_2+e_3=e_4+e_5+e_6+e_7.
\]
Subscripts name the labels. Within each side, number the labels in increasing order. The 48 candidate sites are \(e_i+e_j-e_k\), where \(i<j\) are on one side and \(k\) is on the other. First regard the labels as basis vectors modulo the single relation
\[
 r=(1,1,1,1,-1,-1,-1,-1).
\]

**Two deletions allow at most two insertions; three allow at most three. Four deletions always allow five insertions in this generic group, all of them strictly between their positive anchors in the original interval.** Upon evaluation in an actual maximum-cardinality interval \(B_3\) set, every such augmentation must fail. The failure forces a second balanced identity of order four, five, or six. Its coefficient vector on the original eight labels is linearly independent of \(r\). At most five distinct labels outside the eight occur in that identity.

## The small exchanges

Exchanging sides or permuting one side preserves all generic tests. The table counts unordered compatible subsets of the 48 candidate sites after deleting the indicated basis vectors. A subset is compatible when the surviving basis vectors together with the inserted sites have distinct three-term multiset sums.

| Deleted | Singletons | Pairs | Triples | Four-element subsets |
| --- | ---: | ---: | ---: | ---: |
| 0, 1 | 28 | 14 | 0 | 0 |
| 0, 4 | 24 | 9 | 0 | 0 |
| 0, 1, 2 | 42 | 588 | 1,226 | 0 |
| 0, 1, 4 | 38 | 476 | 949 | 0 |

For deletion of 0 and 1 the 14 pairs match each individual site with its image under interchanging 0 and 1. For deletion of 0 and 4 the nine pairs are \(e_0+e_i-e_j,\ e_4+e_j-e_i\) for \(i\in\{1,2,3\},j\in\{5,6,7\}\); the other six individual sites have no compatible partner. In particular the two-deletion failure is already visible at the level of pairwise compatibility.

The finite comparisons use exact integer sums. Eliminate coordinate seven by replacing a vector \(v\) by \(v+v_7 r\); the surviving seven coordinates determine its class. Each old or candidate vector has coordinates of absolute value at most two in this representation. Thus coefficients in the difference of two triple sums have absolute value at most twelve. Evaluating the seven coordinates at consecutive powers of 32 preserves and detects equality of triple sums by successive reduction modulo 32. The accompanying script checks every relevant subset, pruning a set as soon as a subset is incompatible.

## Interval certificates for the four deletions

Order the eight distinct integer labels and mark which of the two sides they belong to by L and R, choosing L for the side containing the smallest label. In the ordered word let \(s_j\) be the prefix count of L minus that of R after \(j\) labels. The signed sum is minus the sum of \(s_j\) times the positive gaps between successive labels. Therefore some proper prefix has positive count and another has negative count. These conditions leave 21 words.

In the table, 024 denotes the site \(e_0+e_2-e_4\). The listed deletions leave four labels. In every row all five sites have their negative label between their positives in the indicated ordering, all nine resulting labels have different generic three-term multiset sums, and each difference of two inserted sites has a representative with at most two terms per side modulo \(r\).

| Order | Delete | Insert |
| --- | --- | --- |
| LLLRRRRL | 0345 | 034 035 036 134 237 |
| LLRLRRRL | 0135 | 024 035 036 134 237 |
| LLRRLRRL | 0124 | 025 034 036 237 462 |
| LLRRRLLR | 0245 | 024 124 473 572 672 |
| LLRRRLRL | 0124 | 024 025 036 126 237 |
| LLRRRRLL | 0245 | 024 025 026 037 127 |
| LRLLRRRL | 0134 | 034 135 236 452 461 |
| LRLRLRRL | 0123 | 025 125 236 461 472 |
| LRLRRLLR | 0123 | 014 025 125 472 473 |
| LRLRRLRL | 0124 | 014 024 025 036 126 |
| LRLRRRLL | 0124 | 014 024 025 036 126 |
| LRRLLLRR | 0146 | 014 024 035 463 473 |
| LRRLLRLR | 0123 | 014 035 136 473 571 |
| LRRLLRRL | 0124 | 014 025 034 036 462 |
| LRRLRLLR | 0123 | 014 025 126 472 571 |
| LRRLRLRL | 0123 | 014 025 126 472 571 |
| LRRLRRLL | 0124 | 014 015 024 036 126 |
| LRRRLLLR | 0124 | 014 015 026 036 671 |
| LRRRLLRL | 0124 | 014 015 026 036 671 |
| LRRRLRLL | 0124 | 014 015 024 037 127 |
| LRRRRLLL | 0145 | 014 015 016 024 037 |

The between-anchors test directly keeps every inserted site in the original interval. Sites are distinct even after evaluation in any actual \(B_3\) set: a proper signed triple \(u+v-w\), with \(w\notin\{u,v\}\), lies outside \(A\) by two-term uniqueness. Two proper signed triples with equal values yield an equal pair of three-term multisets after transposition. This identifies their negative labels and their unordered positive pairs.

For the length test, let \(v\) be the difference of two candidate vectors. Its coordinates sum to zero. The least number of summands per side among its representatives is
\[
   d(v)=\tfrac12\min_{k\in\mathbb Z}\sum_{i=0}^7 |r_i v_i-k|.
\]
This follows by canceling opposite entries in a chosen representative and using \(r_i^2=1\). Any integer median of the eight values attains the minimum. The checker computes this formula on every inserted pair. A new site minus any old label, including an external label, already has at most two terms per side. An old-old difference has at most one.

## Transfer to a maximum set

Fix the row for an actual integer identity and leave all labels outside the eight in place. The result has one more label and lies in the same interval. If \(A\) was maximum there, two different three-term multisets in the new set must have the same sum. At least one inserted site occurs after common terms are canceled, since the old set was \(B_3\).

Extend the generic group by one free basis vector for each external label. The nine generic core labels together with these independent basis vectors still have unique triple sums: compare the free external coordinates, cancel identical external labels, and apply the core's uniqueness at the remaining size. Uniqueness at size one or two follows by padding equal sums to size three. Thus evaluation of the actual collision yields a coefficient vector which is nonzero in this enlarged generic group.

Moreover its restriction to the eight core coordinates is not a multiple of \(r\). Otherwise the external part alone would give a true integer identity, still balanced because each exchanged label has coefficient sum one and \(r\) has coefficient sum zero. Before any further shortening the number of external terms on either side is at most three. The original \(B_3\) property would make the external difference vector zero, contradicting generic nonvanishing. A rational multiple of \(r\) with integer coordinates is an integer multiple, so this gives linear independence over the rationals after restriction to the eight coordinates.

Finally pair the two colliding triples term by term. Replace each pair difference by the representative with at most two original labels on each side given above. Summing gives a balanced true identity of order at most six, changed only by a multiple of \(r\). Its restriction on the eight coordinates is still independent of \(r\). After cancellation its order is at least four by the original \(B_3\) property. Pairwise changes by \(r\) introduce no external labels; at least one of the six original positions in the collision held an inserted site, so at most five outside labels occur.

If the two triples use a total of \(t\) external positions, there are at most \(6-t\) inserted positions. Directly expanding each inserted site increases the order on each side by one, so the final reduced order can be chosen at most \(\min(6,9-t)\). In particular four external positions cost at most order five, and five external positions at most order four.

This implication is local to an eight-distinct-label identity. Identities with repeated labels require a separate exchange analysis. The implication alone gives no upper bound on the number of compatible identities in an integer extremizer and does not prove the coefficient-one upper bound.

## Reproduction

Run `python3 -I verify_augmenting_exchanges.py` from this directory. It checks the small-exchange counts and regenerates all 21 rows with their maximum pair distance. The certificate is exhaustive finite arithmetic, separate from a Lean checker receipt.
