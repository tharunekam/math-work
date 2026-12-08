# A diameter star below √2: support from several leaves

Suppose the diameter graph of n planar sites is a star at C, with b≥3 leaves and i=n−b−1 isolated vertices. Normalize the second-largest distance to 1 and denote the diameter by D>1. Let s be the distance between the two angularly extreme leaves, and let g be the greatest distance between consecutive leaves in the angular order. When 1<D≤√2 the two conditions

    s² ≥ D²−D√((4−D²)(D²−1)),       g ≤ 2√(D²−1)

imply that the unit distance occurs at most i+4≤n times. Hence the diameter and the unit distance are both rare, at every order. In particular for D≥√5/2 the condition on g is automatic, and if a pair of leaves realizes unit distance then the condition on s is automatic. For D≥√2 the earlier star result applies without restrictions on their spread.

## The supporting normal of an intermediate spoke

Place C at the origin. All leaves have radius D; their pairwise distances are at most 1, so they lie on one short arc of angular span δ≤2 arcsin(1/(2D))<π/3. Rotate to make the first and last angles 0 and δ. Any unit neighbor P of C is an isolate, lies in all unit leaf disks, and has angle in [δ−α,α] with α=arccos(D/2). This interval has width less than π. Set β=arccos(1/D). The first and last leaves and each intervening leaf cover by their closed angular β-neighborhoods all of [δ−α,α] if δ≥α−β and all successive leaf gaps are ≤2β.

Let P have a strictly intermediate angle t among the unit neighbors of C, with angular extremes at t₋<t<t₊. If P were extreme in the set with C removed, it would admit a strictly separating support direction ν: ν·P exceeds the projection of every other site. A direction which even weakly supports P over the two unit neighbors at t₋,t₊ must have angle between (t₋+t)/2 and (t+t₊)/2, as follows by subtracting cosines; both angular gaps are less than π. In particular ν lies inside [δ−α,α]. Some leaf has angular gap ≤β from ν. Its projection on the unit vector ν is at least D cos β=1, while ν·P≤1. This excludes strict separation, even at a tangency. Therefore P is not an extreme point of the set with C removed, and cannot be an endpoint of one of its diameter edges.

Let q count the unit neighbors of C. At least max(q−2,0) isolates are thus excluded as unit-edge endpoints after deleting C. The b−2 intermediate diameter leaves are excluded too. For another leaf the angular gap is strictly less than the total span. For an isolate X, the inequalities |X−L|≤1 give 2X·L≥|X|²+D²−1>0 for each leaf L. Both extreme leaf directions are in the open semicircle facing X, and strict concavity of cosine there makes every intermediate leaf strictly nearer to X than one of the extremes. It follows that unit edges avoiding C have at most i+2−max(q−2,0) participating vertices. The planar diameter bound gives at most this many edges, and adding q yields at most i+4. As the diameter itself has b edges, the stated pair of rare lengths follows.

## Reading the conditions directly from lengths

The leaf span is s=2D sin(δ/2), and each successive chord length with angular gap γ is 2D sin(γ/2). For 1<D≤√2, α≥β. Thus δ≥α−β is equivalent to

    s² ≥ 2D²(1−cos(α−β)) = D²−D√((4−D²)(D²−1)).

The consecutive-gap condition is exactly g≤2D sin β=2√(D²−1). Every leaf chord is at most 1, so for D≥√5/2 this second test always holds. The right side in the first test is strictly less than 1 whenever 1<D≤√2: squaring the equivalent positive inequality gives D²−1 < D²(4−D²), which follows from D⁴≤2D². If a leaf chord has length 1 it must be the extreme chord, so the first test holds as well. This extends the earlier one-leaf tangent argument by allowing different leaves to support different directions.
