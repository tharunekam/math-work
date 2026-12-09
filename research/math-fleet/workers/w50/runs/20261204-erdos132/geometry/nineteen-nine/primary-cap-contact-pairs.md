# Two-contact pairs across a convex chord

Let E be the full diameter-endpoint set of a planar configuration with largest and second-largest distances D>L>0. Assume D²≤2L². Each point of E is a strict extreme point, since a proper convex combination of other sites has distance strictly below D from its proposed diameter mate. Give E its strict convex cyclic order.

Let u be an outsider with uA=uC=L for distinct A,C in E. Suppose V and B are distinct old sites, also distinct from A,C, satisfying VA=VB=D and VC≤L. If B and V lie on opposite sides of the chord AC, the proposed contacts are impossible.

## The cap argument

Normalize L=1 and u=0, and put A=(c,s), C=(c,−s), where c²+s²=1. The bound AC≤D≤√2 gives 0<s≤c.

If the first coordinate of V is at least c, then V lies in the closed unit-disk cap beyond AC. The inequality VA=D≥AC and CircleCapOrder.cap_farthest_endpoint force V=C, contradicting their distinctness. Thus V has first coordinate below c. The chord separation places B strictly beyond c. Write B=(c+p,s−q), with p>0.

The conditions |B|≤1, VA=VB>1, and VC≤1 are precisely the hypotheses of CircleCapOrder.long_pair_short_third_impossible. That scalar lemma gives the contradiction. The argument permits every B and V satisfying the strict chord separation.

## Discrete predicate

For a proposed unordered pair a<c, define side(x) by a<x<c. For either orientation (first,last) of (a,c), choose a diameter mate v of first. Require v distinct from last and v absent from the diameter neighborhood of last. Choose another diameter neighbor b of v, distinct from a,c. If side(b) differs from side(v), reject the contact pair.

The requirements give four distinct old points. They also give VC≤L and the required strict hull separation. Every retained pair is marked according to whether its two endpoints share a diameter mate.

The executable primary-cap-contact-pairs.cjs enumerates all 786 twelve-endpoint diameter orbits and retains the 40 with cover number at least six. On all ten eleven-edge trees, exactly two retained pairs lack a common mate. Their zero-based labels are {0,1} and {6,7}. The affected orbit IDs are 747,748,752,753,755,756,760,768,769,774.

## Frequency consequence

Let U be the outsiders and put u=|U|. The two-contact theorem gives at most two old L-neighbors per outsider. Partition U into C, A, and B, where C consists of two-contact outsiders whose contact pair has a common diameter mate, A consists of the remaining two-contact outsiders, and B consists of outsiders with at most one old contact.

The common-mate obstruction makes C isolated in the outsider L-graph. The strict cone consequence in primary-two-contacts.md makes every outsider neighbor of a vertex of A have outsider degree one. Thus the A–A edges form a matching. Each A–B edge can be charged to a distinct B vertex of degree one. After those vertices are removed, the remaining B–B graph has at most as many edges as vertices by the planar diameter-edge bound. Therefore
\[
e_L(U)\le |B|+\lfloor |A|/2\rfloor,\qquad
e_L(E,U)\le2|C|+2|A|+|B|.
\]
Consequently the total outside contribution is at most
\[
2u+\lfloor |A|/2\rfloor.
\]

TwoContactUniqueness.observer_unique makes all two-contact pairs distinct. If the discrete cap predicate retains q pairs without a common mate, then |A|≤min(q,u). The resulting bound is
\[
e_L(U)+e_L(E,U)\le
2u+\lfloor\min(q,u)/2\rfloor.
\]

For the nineteen-site one-rare board, L has multiplicity at least twenty. With twelve primary endpoints, u=7. Every eleven-edge tree above has q=2, so its old L-graph has at least five edges. This improves the previous three-edge lower bound on those ten orbits. The other thirty retained orbits keep the previous bound.

## Exact checks and proof status

The integer-grid executable examines all 1,805,155 subsets of four through eight sites in the 5×5 integer grid. It finds 385,868 eligible boards, 1,513,570 outsider instances, 32,000 two-contact instances, and 1,396 common-mate instances. Every physical pair survives the predicate, every repeated-pair and common-mate-isolation test passes, and every outside-frequency bound holds.

The geometry and counting argument were independently reviewed by the root agent. The existing Lean scalar cap, two-contact, and uniqueness companions supply the stated ingredients. Their current native verification remains pending. The finite census and strengthened frequency rule are ordinary exact certificates.


## Equality at five old L-edges

For an eleven-edge tree in the retained universe, suppose H=e_L(E)=5. The outside contribution is at least fifteen. Equality in the bound above requires |A|=2 and an A–A edge. That edge forms an isolated component of the outsider diameter graph.

If B were nonempty, equality in the charging bound would require the remaining B–B graph to contain a cycle. A planar diameter graph has odd cycles, and an odd diameter cycle has no disjoint diameter edge. This contradicts the isolated A–A edge. Thus B is empty, |C|=5, and all seven outsiders have two old contacts. The two exceptional contact pairs {0,1} and {6,7} supply the endpoints of the single outsider L-edge. The other five outsiders are isolated in that graph.

Every one of the forty cover-six forests satisfies separationWitness in primary-endpoint-minimum-gap.cjs. The old set has no triangle, no pair with two common diameter mates, and no vertex with two leaf neighbors. For old pairs without a common mate, the Ptolemy argument gives a length strictly greater than 2(D−L)/√3. For common-mate pairs, the additional diameter at one endpoint gives the same strict bound through the three-diameter lemma. Diameter pairs also exceed this threshold.

Each of the five common-mate outsiders has distance
\[
t=\sqrt{D^2-s^2/4}-\sqrt{L^2-s^2/4}
 <2(D-L)/\sqrt3
\]
from its common diameter mate, where s is its contact chord. Thus t is smaller than every old length. The old twelve-point set uses at least eight distances, and the whole board uses nine. Every such t is the same missing global minimum distance d1. In particular, every old pair excludes global rank one.

For fixed D,L,t, subtracting and adding the two square roots determines each square root, hence determines s². The five common contact chords therefore have one shared old length.

## Five distinct common-mate centers

Put δ=D−L. The triangle inequality gives t≥δ. Set x=δ/t, so √3/2<x≤1. Then
\[
D^2+t^2-L^2-\sqrt3Dt
 =Dt(2x-\sqrt3)+t^2(1-x^2)>0.
\]
Put an old center V at the origin and one of its diameter mates at (D,0). Every outsider at distance t from V has horizontal coordinate strictly greater than √3t/2. Two such outsiders lie on a circle arc of angular width less than sixty degrees, so their mutual distance is strictly below the global minimum t. Hence each old center has at most one outsider at distance t.

The five equal common contact chords have five distinct common-mate centers. The primary-five-contact-equality.cjs propagator applies this conclusion when exactly five old pairs can carry L. It removes global rank one from every old domain. For each candidate shared chord rank, it then requires support from at least five different common-mate centers. When exactly five centers support a rank, each center with a unique eligible chord makes that chord mandatory. The propagator retains the union of supports over all eligible ranks.

The grouped-support regression covers 10,864 exact synthetic witnesses and 10,864 domain relaxations that preserve those witnesses. It also verifies all ten missing-support rejections, all thirty inactive diagrams, and the conditional rejection of the previously classified nine-color twelve-point host in orbit 748.

The independent cap and charging review is recorded at commit 121e0641ae17386bf1da6f24b5e0c46246a8290d. The H5 equality, all-pairs separation, and grouped-support review is recorded at commit bbd2caab6ca39b0f37ebfc5b71111e1b949053d2.
