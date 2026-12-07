# Endpoint-distance ordering gives a finite cubic diameter bound

Let a set of m=d+1 distinct integers in [L,L+H] have unique unordered three-term sums, with repetitions allowed. For d>0,
$
24H\ge 6d^3+3d^2+15d-6,\qquad d^3<4H.
$
The estimate holds for any selected finite subset, in particular every interval of ranks in an infinite increasing enumeration. One can retain the rounding and the actual endpoint distribution in the count below.

Translate L to zero. A label p+q-r with p≤q and r distinct from both p and q determines (p,q,r): equality of two labels gives a three-term sum equality, and the unique unmatched negative term and remaining positive pair are recovered from the multisets. Such a label cannot be one of the original points, by padding the resulting two-term equality to a triple. All labels used below lie in [0,H].

* Reserve all m input points. For every three distinct points a<b<c reserve the label a+c-b, which lies between a and c. This accounts for C(m,3) more integers.
* Colour a point left or right according to the nearer endpoint, with an arbitrary consistent tie rule. Order the points by nondecreasing distance δ(x)=min(x,H-x) to that endpoint, resolving equal distances arbitrarily. For each new point z and each pair of distinct *earlier* points u<v on the same side, v-u≤δ(z). Indeed left points lie between 0 and δ(z), and right points between H-δ(z) and H. Thus both z+(v-u) and z-(v-u) lie in the interval. Since earlier same-side points are all on one side of z, exactly one of these two labels has the median point as the negative entry. Reserve the other. The unordered vertex triple and its unique latest member recover the record, so different records give distinct labels.
* For each same-left pair u<v reserve 2v-u; for each same-right pair reserve 2u-v. Range membership follows immediately from the midpoint cutoff. Repeated positive entries distinguish these labels from every distinct-triple record.

Let l_j and r_j be the two colour populations among the first j points, so j=l_j+r_j. Define e(j)=C(l_j,2)+C(r_j,2). The reserved labels prove the exact distribution-sensitive inequality
$
H\ge d+\binom{d+1}3+\sum_{j=0}^{d+1}e(j).
$
The sum up to d counts the labels with distinct entries and the j=d+1 term counts the repeated-positive labels. Since 4e(j)=j^2-2j+(l_j-r_j)^2, this proves the stronger identity-bound
$
24H\ge 6d^3+3d^2+15d-6+6\sum_{j=0}^{d+1}(l_j-r_j)^2.
$
In particular persistent left/right imbalance forces a further cubic diameter loss. For an integer-only version without data on the row, replace e(j) with C(floor(j/2),2)+C(ceil(j/2),2), which includes every unavoidable odd-j unit of squared imbalance.

For every increasing B₃ row a, every b,k≥0, the rank window [b,b+13^k] contains 2^k vertices x such that all forward pairs x<y satisfy (y-x)^3<a_y-a_x. For h>0, apply the diameter bound on the 11h middle ranks of [b,b+13h]. If each of the eleven h-step spans were at most (3h)^3, then (11h)^3<4·11·(3h)^3, contrary to 1331>1188. Use the adjacent cells on either side of a large span as the two child intervals. Monotonicity supplies the forward inequality between every left and every right vertex, and iterate. The prior FifteenCellCliques module implements the same induction with the weaker diameter constant six. Combining these 13-cell blocks with the previously proved common-increment rectangles gives a single infinite clique including any prescribed start, with exponent log(2)/log(13) in all sufficiently large prefixes.

The finite estimate is elementary. Green's stronger asymptotic constant for F₃(N) gives diameter coefficient about 3.5 in the opposite form, and makes a 12-cell branching argument possible at sufficiently large scales. This comparison uses a published asymptotic theorem; the counting proof above supplies an exact numerical inequality at every finite size. See B. Green, *The number of squares and B_h[g] sets*, Acta Arithmetica 100 (2001), 365–390, and the introduction to *The number of B₃-sets of a given cardinality*, https://www.math.tau.ac.il/~samotij/papers/B_3-sets.pdf .
