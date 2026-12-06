# How many descending exchanges can one primitive identity block?

Consider a finite integer $B_3$ set $A$ with a candidate insertion $w=i+j-k$ for distinct $i,j,k\in A$. Call the site genuine when neither $2w$ nor $3w$ is a two- or three-term multiset sum of $A$, respectively. In the pointwise witness count, each genuine blocked site is assigned a reduced equal-sum identity of order four or five. The necessary weighted counts sharpen to

| Exchanges being counted | Necessary bound |
| --- | --- |
| Only the sites $i<k<j$ | $20R_4+2R_5^*\ge J$ |
| Sites that strictly lower the sum of squared distances from a center | $34R_4+3R_5^*\ge J$ |
| An arbitrary one-mark weight | $48R_4+4R_5^*\ge J$ |

Here $J$ counts distinct genuine blocked sites in the indicated family. $R_4$ counts unordered reduced four-term identities, and $R_5^*$ counts unordered reduced five-term identities admitting the repeated-label pattern appropriate to that family. The bounds concern incidences with a *single identity*. They preserve the site count and the terminal-set hypotheses in the preceding witness argument.

## Geometry of an eligible site

Move the quadratic center to zero. When $i<j$ are the two positive labels of a site, replacing at least one of the three anchors lowers its squared cost precisely when

$$
 |i+j-k|<\max(|i|,|j|,|k|).
$$

This always holds for $i<k<j$. If $k<i$ then $i+j-k>j$, so it holds precisely when $i+j<0$. If $k>j$ it holds precisely when $i+j>0$. In the outer cases this follows by comparing the reflected point to the opposite extreme $k$ around the midpoint $(i+j)/2$. For example, if $k<i$ and $i+j\ge0$, then $i+j-k\ge -k$ and $i+j-k>j$, so no anchor has larger absolute value. If $i+j<0$, the absolute value decreases upon reflecting $k$ across this midpoint.

The comparisons depend only on the signs and absolute-value order of the labels. To bound the capacity of a four-term identity, color the four positions on each side with one of two colors. An eligible candidate must choose an unordered pair of distinct positive labels from one side and its single negative label from the other. The signed representation determines the site. Counting labeled position choices bounds the number of sites even with repeated labels. Strict inequalities for all actual candidates persist under sufficiently small perturbations of the eight positions. We may therefore give them distinct, positive absolute values and then normalize the ordered absolute values to $1,\ldots,8$ while keeping their signs. The perturbation is only for bounding the number of eligible position choices and need not preserve the equal-sum identity.

For a fixed sign sequence and coloring in absolute-value order, apply the comparison above to each choice of three positions. The maximum is 34 over the $\binom84\,2^8=17{,}920$ types. For the middle-negative family, ordinary increasing order alone suffices and its maximum is 20 over the $\binom84=70$ colorings.

At order five, if both orientations are possible, each side must have two distinct repeated labels. These four labels form two disjoint pairs. Each of the four candidate assignments takes one pair as its positive labels and a member of the other pair as its negative label. The same enumeration with two positions of each color gives maxima 3 for centered cost and 2 for middle-negative assignments. If only one orientation is possible, at most two negative choices exist. The finite verification below gives all four maxima.

## A site can be blocked after every anchor deletion

Take the following sides of a squarefree four-term identity:

$$
 U=\{-372,-1225,-2288,-3583\},\qquad
 V=\{1962,-2037,-2908,-4485\}.
$$

Both sums equal $-7468$. The eight-element set $A=U\cup V$ is $B_3$. Its only collision of unordered four-term multisets is the displayed identity, as checked below. For $i,j\in U$ distinct and $k\in V$, let $w=i+j-k$. Then

$$
 w+\sum_{u\in U\setminus\{i,j\}}u=\sum_{v\in V\setminus\{k\}}v .
$$

Both sides involve only $w$ and the five *nonanchor* old marks. The collision persists after deleting any of $i,j,k$, even after deleting all three simultaneously. If any one of the five other marks is deleted, the pair collision $w+k=i+j$ persists and can be padded with a retained label. The argument works with $U,V$ interchanged. All 48 assignments produce different genuine sites. For each of these sites, exactly 15 two-mark deletion choices permit its insertion while retaining $B_3$. They are precisely the choices of one of its three anchors and one of the other five marks.

In particular this is a terminal example for an explicit arbitrary weight. Assign cost zero to the 48 sites, cost one to $A$, and cost two elsewhere. Every strictly cheaper one-mark replacement would insert a blocked site. Exactly 34 of the 48 assignments also satisfy the centered quadratic descent test for center zero, attaining the order-four capacity in that row. The set itself need not be terminal for the quadratic weight.

For order five, use the reduced identity with multiset sides $(304,304,146,146,-38)$ and $(371,371,-294,-294,708)$. Both sides sum to 862. Its six distinct marks form a $B_3$ set. All four assignments from the repeated-label pairs yield genuine sites. For instance $w=304+146-371=79$ gives $2w-38=2(-294)+708$. Each such witness avoids all three anchors. Three of the four sites lower centered cost.

The example shows why asking for a witness under all three anchor deletions need not force even a second four-term identity. A single disjoint-support witness can survive all three tests. These finite capacities tighten the incidence inequality. They still leave the pointwise coverage of all required sites, and the coefficient-one upper bound, open.

## Reproducible finite verification

The code uses only Python's standard library. The signed normalization in the preceding argument makes the search exhaustive over real order types for the centered inequality.

~~~python
from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def multisums(labels, length):
    return [sum(t) for t in combinations_with_replacement(labels, length)]


def is_b3(labels):
    rows = multisums(labels, 3)
    return len(rows) == len(set(rows))


def assignments(left, right):
    for positive, negative in ((left, right), (right, left)):
        for i, j in combinations(positive, 2):
            for k in negative:
                yield i, j, k


def centered(i, j, k):
    return abs(i + j - k) < max(abs(i), abs(j), abs(k))


def capacities(h):
    indices = range(2 * h)
    best_middle = best_centered = 0
    for side in combinations(indices, h):
        other = [i for i in indices if i not in side]
        choices = tuple(assignments(side, other))
        # For the middle test take the indices as ordinary increasing order.
        best_middle = max(best_middle, sum(i < k < j for i, j, k in choices))
        for signs in product((-1, 1), repeat=2 * h):
            z = [s * (r + 1) for r, s in enumerate(signs)]
            hits = sum(centered(z[i], z[j], z[k]) for i, j, k in choices)
            best_centered = max(best_centered, hits)
    return best_middle, best_centered


def check_example(A, choices):
    assert is_b3(A)
    two, three = set(multisums(A, 2)), set(multisums(A, 3))
    sites = set()
    for i, j, k in choices:
        w = i + j - k
        assert w not in sites and w not in A
        assert 2 * w not in two and 3 * w not in three
        sites.add(w)
        for removed in A:
            assert not is_b3((A - {removed}) | {w})
    return sum(centered(i, j, k) for i, j, k in choices)


assert capacities(4) == (20, 34)
assert capacities(2) == (2, 3)
U = {-372, -1225, -2288, -3583}
V = {1962, -2037, -2908, -4485}
A = U | V
assert sum(U) == sum(V) == -7468
counts = Counter(multisums(A, 4))
assert {t: n for t, n in counts.items() if n > 1} == {-7468: 2}
choices = tuple(assignments(U, V))
assert len(choices) == 48 and check_example(A, choices) == 34
for i, j, k in choices:
    anchors = {i, j, k}
    w = i + j - k
    for pair in combinations(A, 2):
        succeeds = is_b3((A - set(pair)) | {w})
        assert succeeds == (len(anchors.intersection(pair)) == 1)

U5 = (304, 304, 146, 146, -38)
V5 = (371, 371, -294, -294, 708)
assert sum(U5) == sum(V5) == 862
choices5 = tuple(assignments((304, 146), (371, -294)))
assert check_example(set(U5) | set(V5), choices5) == 3
~~~
