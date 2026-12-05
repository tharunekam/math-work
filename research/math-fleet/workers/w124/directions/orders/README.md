# Order eleven in a 2-(66,6,1) direction design

The results concern possible automorphisms of a direction design. They do
not imply nonexistence of the 133-point space.

## Fixed points

Let an automorphism move y. Every block through y containing two fixed
points must be invariant and therefore contains its image g(y). Only one
block can contain the pair y,g(y). Of the 13 blocks on y, twelve have at
most one fixed point; the remaining one has at most four. Thus a nonidentity
automorphism fixes at most 16 points. For prime order p at least 7 a fixed
block consists entirely of fixed points. Consequently a fixed set of size
f at least two is a Steiner 2-(f,6,1) subdesign, and an outside point has
at most one fixed point on each incident block, so f≤13. The congruences
(f−1)/5 and f(f−1)/30 integral allow only f=6 in that range. With f=0
or 1 also possible, p divides one of 66, 65, 60, leaving 11 and 13.
An element of order eleven acts with six point orbits of size eleven and
thirteen block orbits of size eleven.

The PSL(2,11) duad test in the companion directory also rules out every
transitive degree-66 action of this group. An index-66 subgroup has order
10, so its unique subgroup of order five is normal. The 66 subgroups of
order five in PSL(2,11) are conjugate (each fixes one pair among the 12
projective points and is the multiplicative order-five group fixing that pair).
Their normalizers have order 10. Thus every such index-66 subgroup is a duad
stabilizer.

## Groups of order 55 and 110

A group of order 55 has a unique Sylow 11-subgroup and a complement of
order five. The complement acts on the six 11-point fibres with cycle sizes
either 1+1+1+1+1+1 or 5+1. If it commutes with the order-11 subgroup,
it fixes all points of every fixed fibre. A nonidentity complement therefore
fixes 11 points in the second case, or acts trivially in the first. The
11-point case is impossible: a block containing two fixed points must be
invariant and have six fixed points, since a fixed block has either one or
six fixed points. An 11-point subdesign would have 11/3 blocks.

In the nonabelian case choose a complement generator inducing multiplication
by 3 on F11. Shifting the origin of each fibre puts its action in the form
(i,x) ↦ (h(i),3x). On a fixed fibre this is a change to its unique fixed
point. Around a length-five cycle choose an initial origin and propagate
by h; consistency follows from h⁵=1. Every block orbit has length 11 or
55. Writing their numbers t and s gives t+5s=13. Every size-11 block orbit
has a representative fixed by this order-five complement.

If h fixes all six fibres, an h-fixed block consists of six fixed points
or a single fixed point and a five-cycle in one fibre. Five points in one
11-fibre cannot occur in a base block: they determine ten pairs while its
11 translates can use only five undirected within-fibre difference classes.
Only one orbit is available, fewer than the three required.

If h rotates five fibres, its sole fixed point lies in the stationary fibre.
An h-fixed block must include that point and a five-cycle in the other
fibres. There are eleven choices indexed by z in F11. They have one point
on each fibre. If the large block representatives have stationary-fibre
weights w, replication there gives t+5Σw=13 and stationary-fibre pair
coverage gives Σ binom(w,2)=1. Since t≤11 and t+5s=13 these require
t=3 and s=2, with large weights 2 and 0.

The group acts freely on unordered point pairs, with 39 pair orbits. For
weight 2 it acts regularly on stationary-fibre pairs, so normalize that
pair to {0,1}. For weight 0 the group is regular on the other 55 points,
so enumerate six-blocks containing one given point and normalize the six
possible translates. For a large block each of its 15 pairs must have a
distinct orbit. Each small block covers three pair classes. The program
tests complements of the two large masks against all 165 triples of small
masks. There are zero covers. A second implementation using array arithmetic
reproduces the counts. Since every group of order 110 has a unique Sylow
11-subgroup and the inverse image of a Sylow five in its quotient has
order 55, no order-110 group occurs either.

    g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic affine55.cpp -o affine55
    ./affine55 candidate-
    python3 -B crosscheck55.py

## Cyclic actions of order 33 and 66

A cyclic-33 action is semiregular. Its commuting order-three element must
act on the six 11-fibres in two 3-cycles: fixing three fibres fixes 33
points, exceeding 16, and fixing all fibres fixes every point. Use two
copies of Z/33. A short block orbit must have length 11, be stabilized by
the order-three subgroup, and consist of one coset of that subgroup in
each fibre. Two cosets in one fibre would use the same within-fibre
difference twice. Two short block orbits likewise reuse this difference.
Since 143/11≡1 mod 3, there is exactly one short orbit. Normalize its
representative to {0,11,22} in each fibre.

Four full orbits remain. If their first-fibre weights are w₁,…,w₄, then
Σw=12 by replication, and Σ binom(w,2)=15 by the remaining within-fibre
differences. Thus Σ(w−3)²=6. Up to interchanging the two fibres, the
weights are 1,3,4,4. The small orbit uses one unordered difference in each
fibre and three between fibres, leaving 60 distinct difference classes. The
program enumerates every translation orbit of the four weights meeting the
pair-packing condition, reduces the first weight-one row under units of
Z/33 and second-fibre shifts of 11, and checks each complement. It finds
zero covers.

    g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic cyclic33.cpp -o cyclic33
    ./cyclic33 candidate- all

For a direct parity proof against a regular cyclic action on Z/66, a block
with stabilizer containing a nonzero translation t contributes six ordered
pairs of difference t. Its orbit length must be at most 11. Stabilizers
act freely on the block, so a short orbit has length exactly 11 and its
blocks are the 11 cosets of the subgroup of order six. This unique short
orbit and two long orbits are required by the block count. The cosets
contribute 99 pairs between the parity classes. The remaining two base
blocks must together contribute (33²−99)/66=15. A 6-block with a odd
points contributes a(6−a) in {0,5,8,9}, and no two such numbers sum to 15.
