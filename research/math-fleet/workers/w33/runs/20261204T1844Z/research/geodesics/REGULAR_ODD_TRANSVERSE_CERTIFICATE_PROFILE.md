# Exact transverse cylinder profile in regular, spectrally extremal odd cubes

For every h≥1 and n=4^h, the recursive Q4 product described below is
C4-free, regular of degree (n+√n)/2, and has the maximum possible edge
density among all signings with odd face products. Fix **any** direction i.
For an i-transverse coordinate face F, let p_i(F) be the fraction of
corresponding i-edges retained. For every integer 0≤k≤n−1 put

    b = min(h, ⌊log₄(1+3k/2)⌋).

The exact profile over all faces fixing at most k transverse bits is

    max_F |2p_i(F)−1| = max_F (2p_i(F)−1) = 2^(b−h).                        (1)

In particular every transverse face of codimension k satisfies

    |2p_i(F)−1| ≤ √((1+3k/2)/n).                                           (2)

Every transverse face of codimension o(n) has open density tending to
one half, uniformly in the direction and in the fixed coordinates and
values. The minimum size of an exactly positive certificate for any
direction is 2(n−1)/3. These statements hold inside an exactly
regular family attaining the upper bound for odd-face signings.

## Base signing and recursion

Use the verified Q4 base from
`../overlap/verify_regular_odd_links.py`. In vertex order 0 through 15
its unique missing coordinate, numbered 0 through 3, is

    3,1,2,1,0,0,2,3,3,2,0,0,1,2,1,3.

For each coordinate a the missing label is unchanged on flipping bit a
at a vertex whose missing label is a. Its negative transverse sites in
Q3 are one antipodal pair. These facts follow immediately from the list.
The missing edges form a perfect matching. No face contains two missing
edges, because adjacent missing edges would share a vertex and opposite
parallel missing edges would have adjacent transverse sites, whereas
the two negative sites of any direction have distance three. The eight
missing edges each belong to three faces and Q4 has 24 faces, so every
face has exactly one missing edge. The four base signs τ_a, each +1 on
retained edges and −1 on missing edges, have constant row sum 2.

The product on 4^h coordinates uses four blocks of 4^(h−1) coordinates.
Let P be the four block parity bits. The sign of a direction lying in
block a is τ_a(P) times its depth-(h−1) internal sign in that block.
At depth zero use the single identically positive direction. This
defines undirected signs because τ_a ignores parity bit a, and the
internal sign ignores its own coordinate.

For a face within a block, its outer sign is unchanged as that block's
parity changes, and occurs four times in the face product. The inner
face has product −1. For a face meeting two blocks, each inner sign
occurs twice with identical value, while the outer factors traverse an
odd base face. Hence every face has product −1. Induction on the row
sum gives 2^h=√n, since the internal signed degree is constant and the
four outer coefficients sum to 2. The retained degree is (n+√n)/2.

To see the claimed optimality in this class, let S be any signed cube
adjacency with product −1 on every face. The two length-two paths between
vertices at distance two have opposite signed products. The diagonal
entries of S² are n and all its other entries vanish. Thus S²=nI and
the mean signed degree is at most √n by Cauchy–Schwarz applied to the
constant vector and its image under S. Our regular product attains it.

## Conditional expectations along a leaf path

Represent coordinates by leaves of the depth-h balanced four-ary tree.
For a fixed leaf i expand its recursive sign into h factors. At each
ancestor its factor is a base sign on the three parity bits of the
sibling subtrees strictly off the path to i. The sibling groups at
different levels use disjoint raw coordinates. At level ℓ counted from
the leaf, each of the three groups has size 4^ℓ, for 0≤ℓ<h.

Under uniform measure on a transverse face F, a sibling parity is
uniform unless every raw bit in its group is fixed. All these varying
parities are mutually independent, and the h factors are independent.
When at most one sibling parity is fixed at a level, the factor has
mean 1/2. With zero fixed parities, two of the eight states have sign
−1. With one fixed, exactly one of the four consistent states is
negative because the two negatives are antipodal.

Call a level spoiled if at least two sibling subtrees are fixed in
full. Spoiling b' levels requires at least

    2(1+4+⋯+4^(b'−1)) = 2(4^b'−1)/3

fixed raw bits, since the sibling groups are disjoint and the smallest
b' group sizes minimize this cost. Thus b'≤b. Each spoiled factor has
absolute mean at most one. Multiplying the independent factor means
gives the upper bound 2^(b−h) in (1).

Conversely fix two sibling subtrees at each of the b smallest levels,
using exactly 2(4^b−1)/3≤k bits. Choose their two parity values to
agree with neither joint restriction of the two antipodal forbidden
patterns. Such a choice exists, since these forbidden patterns give
two of the four possible pairs. The factor is then identically +1.
Make these choices independently across the disjoint groups and leave
higher levels unrestricted. Their means are 1/2, so the product mean
is 2^(b−h) with positive sign. This proves both maxima in (1).

Finally 2^b≤√(1+3k/2) and 2^h=√n give (2). A face is fully positive
only if b=h, which costs at least 2(4^h−1)/3 bits, and the preceding
construction attains this cost. The density surplus 1/(2√n) still
tends to zero. Exact unrestricted edge optimality for these graphs is
not asserted.
