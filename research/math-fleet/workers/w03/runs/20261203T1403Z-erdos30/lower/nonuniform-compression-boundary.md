# Exact boundaries for nonuniform compression of Sidon rulers

Prepared 2026-12-03 14:32 UTC for the lower-bound lane of `Erdos30.erdos_30`.

## Scope

The full target remains unsolved. This note gives an exact criterion for compressing one internal gap and an infinite counterexample to a possible local-search principle. It does not rule out compression of Singer rulers, simultaneous changes to many gaps, jumps of more than one unit, temporary gap increases, deletion of marks, or a new construction. No historical novelty is claimed.

Here a Sidon ruler is an increasing finite integer sequence whose positive pairwise differences are all distinct. This is equivalent to the strict Sidon convention in the pinned `IsSidon` definition, where repeated summands are allowed.

## 1. Exact criterion for a shift across one cut

Let A be an integer Sidon ruler. Partition its marks into two nonempty sets L and U with every element of L smaller than every element of U. Put

    g = min(U) - max(L),
    D_cross = {u-l : u in U, l in L},
    D_within = {x-y : x,y in L, x>y}
               union {x-y : x,y in U, x>y}.

For an integer t satisfying 0<=t<g, replace A by

    A_t = L union {u-t : u in U}.

All marks remain distinct and their order is preserved. Then the following equivalence is exact:

    A_t is Sidon  <=>  (D_cross - t) intersect D_within is empty.

Equivalently, the forbidden positive compression amounts are precisely

    {c-w : c in D_cross, w in D_within} intersect {1,...,g-1}.

### Proof

The positive differences within each side remain unchanged. The crossing differences all decrease by the same t. Since the original ruler is Sidon, the within-side differences are mutually distinct, as are the crossing differences. Therefore the only possible new collision is an unchanged within-side difference equaling a shifted crossing difference. This proves both directions.

This criterion has no probabilistic or equidistribution assumption. A large empty gap by itself does not imply that a chosen positive amount of its length can be removed. The cut has to avoid the displayed exact difference-of-difference set.

## 2. Exponentially long local minima for unit gap compression

For every k>=2 define

    A_k = {2^j - 1 : 0<=j<k}.

It has k marks and span 2^(k-1)-1. It is a Sidon ruler. Nevertheless, shortening any one internal gap by one unit, while preserving every other gap, either identifies two marks or destroys the Sidon property.

### The Sidon property

For 0<=i<j<k, a positive difference is

    (2^j-1) - (2^i-1) = 2^i(2^(j-i)-1).

Its exact power of two divisor is 2^i, since the other factor is odd. Equality of two positive differences first forces equality of the lower indices i, and then equality of the upper indices j. Thus all positive differences are distinct.

### Every unit gap reduction fails

Choose the gap between indices i-1 and i, where 1<=i<k. Shortening exactly this gap by one means subtracting one from every mark with index at least i, leaving all earlier marks fixed.

If i=1, the mark 2^1-1=1 becomes 0, so the number of distinct marks drops.

If i>=2, the three retained marks with indices 0, i-1, and i become

    0,  2^(i-1)-1,  2^i-2.

They form a nonconstant three-term arithmetic progression because

    0 + (2^i-2) = 2(2^(i-1)-1).

This is a forbidden equality under the strict Sidon convention. Equivalently, the new crossing difference from index i-1 to i equals the unchanged difference from index 0 to i-1.

In the criterion of Section 1, the original crossing difference c=2^(i-1) and the unchanged within-side difference w=2^(i-1)-1 satisfy c-w=1. Thus the proof also identifies the exact obstruction certificate at each cut.

### These local minima are far from a global optimum

An elementary comparison requires no prime-gap input. For the same k, the k integers

    B_k = {2k^2 j + j^2 : 0<=j<k}

form a Sidon ruler of span less than 3k^3.

Indeed, equality of two pair sums gives

    2k^2(i+j-r-s) = r^2+s^2-i^2-j^2.

The right side has absolute value at most 2(k-1)^2, strictly smaller than 2k^2, and is divisible by 2k^2. It is therefore zero. Hence i+j=r+s and i^2+j^2=r^2+s^2. Subtracting the squares from the square of the common sum gives ij=rs. The two pairs are roots, with multiplicity, of the same quadratic polynomial, so their unordered pairs agree. The claimed span bound follows directly from the formula.

Consequently the ratio between the span of the unit-gap local minimum A_k and the span of this explicit alternative is at least

    (2^(k-1)-1)/(3k^3),

which tends to infinity exponentially up to the polynomial factor. Local inability to reduce any individual gap by one therefore gives no polynomial upper bound on a ruler's span.

## 3. A sharper small example for contraction-only maps

There is also an exact four-mark example showing that allowing several simultaneous gap decreases does not necessarily reach a globally shortest ruler.

Start with the Sidon ruler {0,1,3,9}. Consider any increasing integer image obtained by reducing its three gaps independently, without ever making a gap larger. Translate the first mark to zero. If all four marks remain distinct, the second mark must be 1, while the third is 2 or 3. A third mark of 2 creates the progression 0,1,2, so it must remain 3.

If the final mark is at most 6, it is 4, 5, or 6. Each choice violates strict Sidon:

    4: 0+4=1+3,
    5: 1+5=3+3,
    6: 0+6=3+3.

Thus every such Sidon image has span at least 7; {0,1,3,7} attains 7. But {0,1,4,6} is a Sidon ruler of span 6, its positive differences being exactly 1,2,3,4,5,6. The globally shortest four-mark span is indeed 6, since there are six distinct positive differences and each is at most the span.

The source ruler is itself a cyclic (13,4,1) Singer difference set: its positive differences {1,2,3,6,8,9}, together with their negatives modulo 13, partition all twelve nonzero residues. Thus Singer perfection alone does not repair the assertion for a fixed placement. However, the unit multiplier 2 changes the set to {0,2,5,6} modulo 13, which already has optimal span 6. Optimizing the affine copy is a genuine escape operation in this example.

This is a finite obstruction to the universal assertion that a given ruler can always be made globally shortest by reducing gaps alone. It does not give an asymptotic lower bound against all affine copies or all contractions of Singer rulers.

## Consequence for the active research route

A proof based on nonuniform compression needs an invariant or existence theorem beyond local shortening. In particular, neither absence of a legal one-unit shortening nor monotone contraction to a local minimum certifies a span close to k^2. A viable construction may need coordinated moves that increase some gaps, a jump over a forbidden compression amount, or a new source set. None of those operations is proved here to deliver the all-epsilon target.

The original exact criterion, infinite family, polynomial comparison, and four-mark argument were independently reviewed by `prize_scout` on 2026-12-03; all were confirmed. The explicit modulo-13 calculation above is an additional directly displayed check.
