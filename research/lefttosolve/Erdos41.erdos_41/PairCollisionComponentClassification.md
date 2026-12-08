# Pair-collision component classification in integer B3-plus rows

w48, Erdős 41. Written mathematics. This strengthens the pair-free primitive
third-moment reduction, and does not prove or disprove the unrestricted root.

## The classification

Let A be a finite or countable set of distinct integers with the B3-plus
property: equal triple sums (repetitions allowed) always have a site in
common across the two sides. A primitive pair collision is a nontrivial
equality of two unordered pair multisets. Its sides have disjoint supports
by cancellation. Its support is a four-site set, or a three-site arithmetic
progression with doubled midpoint. On a fixed four-site support the relation
is unique up to orientation, since for a<b<c<d the only possible disjoint
pair equality is a+d=b+c.

Form the graph whose vertices are four-site supports, with adjacency
when they intersect. Every connected component of this graph has the
following structure. Its sites are partitioned into disjoint two-site
blocks P_i, i in a finite or countable index set, with at least two blocks.
The four-site supports of the component are exactly P_i union P_j for i!=j.
Moreover either all P_i have the same sum (reflection type), or all P_i have
the same positive difference (translation type). A single isolated
four-support can always be taken to be reflection type.

A three-site collision intersecting a four-support component is necessarily
of reflection type: its two endpoints form one of the P_i and its midpoint
is the common half-sum. The midpoint lies outside every four-support
component. If it is present, EVERY block of that reflection component
has that same midpoint and yields an AP. All remaining three-supports
are pairwise disjoint and are disjoint from the four-support components
and their attached midpoints.

### 1. Exact sign compatibility

Write a primitive pair relation as a signed integral vector r on A with
positive mass 2 and negative mass 2. Its entries are ±1 except for a
possible ±2 at an AP midpoint. Let r,s be two such vectors with distinct
supports, and suppose x lies in both. Reverse one relation if necessary
to align the signs at x. Subtract the two oriented pair equalities,
then cancel one copy of x from the common side of the resulting
four-term equality. This is an exact three-versus-three equality.
An entry can remain common across the two triple sides only if another
shared site has aligned signs, or if both relations doubled x. Indeed
the two original pair equalities each have disjoint positive and negative
support; the only common sites in the new equality are aligned-sign
sites from different relations, and x is gone unless both doubled it.

If at least one relation has four sites, the doubled exception is absent.
Partition the shared sites by whether the original signs agree or
disagree (before any orientation change). Every nonempty class must
have at least two sites: align at any member and apply the preceding
argument. For distinct four-supports the intersection has size at most
three. For a four-support and an AP the same is true. It follows that
a nonempty intersection has size two or three and all signs align
after one global orientation. Size three is impossible. For two
four-supports subtraction then gives a one-term equality between the
distinct outside sites. For a four-support and an AP subtraction leaves
one copy of the AP midpoint and the distinct outside site of the
four-support, again with opposite coefficients and thus equal values.
Both contradict distinctness. Consequently every intersection involving
a four-support has size zero or two, with signs aligned on the two
common sites. In the four-four case subtraction gives a new four-support
which is their symmetric difference.

### 2. The four-support components

If there is just one edge, its two equal-sum sides give the desired
two blocks. Otherwise pick intersecting four-supports E,F. Their common
pair P and their two disjoint complements Q,R partition six sites. By
section 1 all three pair unions are supports. If the signs inside P agree,
the signs inside Q and R also agree, so all three pairs have equal sum.
If the signs inside P are opposite, Q and R also have opposite signs and
the absolute differences of the three pairs agree. Orient a pair by its
smaller and larger endpoint in the latter case.

Inductively suppose k>=3 blocks have been obtained and every union of
two is a four-support, of one fixed type. Let G be a further four-support
touching their union. Put c_i=|G intersect P_i| in {0,1,2}. Since G
intersects every old union P_i union P_j in an even number of sites
(including 4 when equal), all c_i have the same parity.

Odd parity is impossible. It would select one vertex from every P_i,
and hence at least three selected vertices from distinct pairs. In
reflection type give each site of a pair internal sign +1. In translation
type give the larger site sign +1 and the smaller site sign -1. The
relation on P_i union P_j has the internal signs of one pair and the
negatives of the internal signs of the other. By sign compatibility
of G with each such union, the ratio of G's sign to its site's internal
sign would have to be opposite for each pair of the three selected
vertices. Three signs cannot be pairwise opposite.

Even parity means G contains whole old pairs only. If it contains two
it is an old pair union. Otherwise it contains one whole pair and two
new vertices. Sign compatibility on the old pair and the balanced
two-versus-two equation force the new pair to be of the same type,
with the same sum or positive difference. Add it. Every union of the
new pair with an old pair is a four-support by the common sum or
difference equality, and belongs to the same component.

This induction exhausts each finite connected component. For a countable
component enumerate its supports and add each via a finite path from the
already constructed part, visiting any newly encountered edges in path
order. The disjoint blocks are never altered. Their union gives the
same classification in the countable case. Distinct components have
disjoint site unions by definition.

### 3. Attachment of APs

Let T be an AP support touching a four-component. If the component has
at least three blocks, its intersection counts c_i obey the same parity
argument as above, since every pair union intersects T in 0 or 2.
Odd parity again requires three pairwise opposite sign ratios, using
the signs (not the magnitudes) of the AP coefficients. Thus T contains
one full pair P and a third site outside the component. If the component
has only two blocks, its only four-support has a two-site intersection
with T. Choose its reflection pairing (equal-sum sides). If that
intersection is not an equal-sum pair, the intersected sites have
opposite signs in the four-relation, and so do their two complementary
sites. The intersection and its complement are disjoint equal-difference
pairs by that relation.

In either case, if the intersected pair has opposite internal signs,
T must double one of its two sites, by sign compatibility. Write the
pair as {u,v} with u<v and delta=v-u. The third site is u-delta or
v+delta. The newly extended pair (the doubled endpoint and the new
site) also has difference delta. Together with another old
equal-difference pair it forms a four-support intersecting the old
four-support in exactly three sites, forbidden by section 1.
Here the complementary pair in the two-block case supplies that other
pair. Hence the intersection is a reflection pair P, both endpoints of T.
The third site is necessarily their common midpoint. It cannot be
inside this component (already excluded), or in any other four-component:
some support there would intersect T in just that site. If the midpoint
exists, all reflection pairs form APs with it. In particular it is
unique for that component.

If two APs are disjoint from four-supports and share just one site,
the original singleton-intersection argument forces it to be their
common doubled midpoint. The four distinct other endpoints form a
four-support, contradiction. If they share two sites, the common
midpoint exception is impossible (same midpoint and one same endpoint
forces the other endpoint to agree). The sign-compatibility argument
therefore aligns signs on both common sites. They cannot both be
endpoints of both APs (unique midpoint), nor can exactly one of
the two APs double a common site (incompatible relative signs). They
must double different common sites. Subtract the aligned relations:
the residual coefficients on these two common sites are ±1, and
the two other distinct sites also have coefficients ±1. This is a
four-support (total mass 2 on each side), again impossible. Distinct
AP supports cannot share three sites, by uniqueness of the midpoint
in an ordered integer triple. This proves all the residual APs are
disjoint. A residual AP also cannot touch an attached midpoint: if
it did, it would share only that midpoint with an attached AP and
the four endpoints would give a four-support. Similarly two distinct
reflection components cannot share an attached midpoint; endpoints
of their APs would form a four-support joining the components.

## 4. Sharp half-prefix extraction and exact pair energy

Take the disjoint pairs from the four-components, and the endpoint
pair from each isolated AP. These form a matching M on A. Every primitive
pair collision contains at least one complete member of M. Colour each
pair bichromatically, and assign unmatched sites arbitrarily. Every
colour class has unique pair sums; since A is B3-plus, cancelling a
common site in every triple equality now proves ordinary B3. For ANY
enumeration, put the earlier site of each pair in colour 1 and all
unmatched sites in colour 1. That class meets every prefix in at least
ceil(n/2) sites. The same holds for nonnegative weight level sets in
decreasing weight order, hence also for total weight. This is a single
selection, not an upper-density pigeonhole.

The retention factor 1/2 is best possible as a uniform asymptotic
guarantee: for an ordinary B3 donor P of k sites, A={4p,4p+1:p in P}
is B3-plus (see PairFreePrimitiveThirdMoment.md). Any ordinary B3
subrow of it can contain at most one complete pair {4p,4p+1}, since
any two complete pairs give a pair collision. Thus its size is at most
k+1. This also gives examples of critical cubic diameter by finite
cubic B3 donors, but not an infinite cubic parent. Symmetric examples
with or without midpoint are obtained from the two signs of a
superincreasing donor, e.g. {M±8^i}; the equality of triple sums
forces all signed coefficients equal by base-8 uniqueness. Disjoint
equal triples would then have to consist of opposite pairs on each
side and, if present, the same midpoint, impossible by odd length.

For a finite row let k_i be the number of pairs of component i and
epsilon_i be 1 if its midpoint is present, 0 otherwise (translation
components have epsilon_i=0). If q is the number of isolated APs, then
the exact pair collision counts are
    P4 = sum_i binom(k_i,2),   P3 = q + sum_i epsilon_i k_i.
Consequently P3 <= n/2, and if P4 >= c n^2 then some component has
k_i >= 4 c n+1 (use sum_i k_i <= n/2 and
P4 <= (max k_i -1)n/4). Thus a macroscopic pair-energy surplus must
come from a macroscopic reflection or equal-difference component,
not from an arbitrary intersecting hypergraph. No assumption on
physical diameter is needed.

Combining the matching with the existing linear disjoint-triple
collision extraction improves the lower rank density guarantee to
(1/2) max_p(p-Cp^2), instead of 1/4 times that quantity, and a
finite cubic B3-plus prefix at price D gives an ordinary prefix of
length ceil(n/2) at price <=8D. The structural classification is
stronger than just the retention constant: all possible repeated
pair relations on a B3-plus candidate are explicitly accounted for.
This does not restrict the genuine B3 case (all components empty)
and supplies no contradiction for arbitrary cubic budgets. In
particular it does not justify a six-distinct-only B3-star relaxation,
whose repeated-summand relations need not have the sign compatibility.

Exact native regression in verify_pair_collision_components.js checks
the classification, matching, arbitrary-order prefix bounds, and
actual B3 colours. No pinned Lean verdict; no root submission.
