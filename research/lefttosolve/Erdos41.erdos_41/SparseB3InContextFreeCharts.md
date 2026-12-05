# A single context-free chart has a B₃ subset with superquadratic logarithmic growth

There is a fixed base-four context-free Sidon digit language P and an infinite ordinary B₃ subset A of its integer values such that, for every sufficiently large X,

    |P∩[0,X]| ≍ (log X)³,        |A∩[0,X]| ≳ (log X)^(13/5).

This lower bound applies to a single subset simultaneously at all heights. It complements the [relative-density theorem](ContextFreeB3RelativeDensity.md), which forces A to have zero relative density in any cubically growing fixed context-free chart. A cannot itself have a context-free base-four language by the [sharp quadratic bound](ContextFreeB3Sharp.md).

## Six marker digits

Use nonnegative parameter points v=(x,y,z) and directions

    d₁=(1,0,0), d₂=(1,1,0), d₃=(1,2,0),
    d₄=(1,2,1), d₅=(1,2,2), d₆=(2,2,2).

Write F(v)=Σ_{i=1}^6 4^(6⟨dᵢ,v⟩+i−1). The six marker positions strictly increase. The five gaps between them, after accounting for the markers, are 6y,6y,6z,6z,6x in low-to-high order, followed by 6x trailing zeros below the first marker when read high-to-low. Equivalently the high-to-low word is

    1 0^(6x) 1 0^(6z) 1 0^(6z) 1 0^(6y) 1 0^(6y) 1 0^(6x).

A context-free grammar matches the two outer x-blocks and generates the inner paired z- and y-blocks independently. Its length is 6+12(x+y+z), and x,y,z are recoverable from the word. This gives cubic growth in the length bound.

In a sum of up to three words no digit carries. The six position residues modulo six recover the projection multiset along each dᵢ. Thus a triple collision is exactly a collision of all six projection multisets. The six directions do not lie in two planes through the origin. Their only dependent triples of distinct vectors are {1,2,3}, {1,5,6}, {3,4,5}; no two of these triples are disjoint and no four lie in a plane, as seen by taking the twenty 3-by-3 determinants. If two pairs of input points had the same projection multisets, any point not shared with its competing pair would force every direction into one of the planes orthogonal to its two differences. Hence the image of F is Sidon.

## A five-dimensional upper bound on genuine triple trades

In the parameter box [N,2N]³ there are O(N⁵) unordered pairs of unequal three-multisets with the same image sum, and every such pair uses six distinct points. Here is a geometric proof of both facts.

Write L₁,L₂,L₃ and R₁,R₂,R₃ for the two triples. A common point would cancel, giving identical pairs by Sidon. Their centroids coincide since the six directions span three dimensions. Center each triple there. For a vector u∈ℝ³, let f(u) be the three scalar projections of the centered Lᵢ onto u in their fixed order, and define g from R. Their target is the Euclidean plane E={(s,t,v):s+t+v=0}. At each dᵢ the two projected triples are permutations, so ‖f(dᵢ)‖²=‖g(dᵢ)‖². The matrix with i-th row (a²,b²,c²,ab,ac,bc), where (a,b,c)=dᵢ, has determinant 16. The difference of those two squared norms is therefore the zero quadratic form. The maps f,g have the same kernel and differ by an orthogonal map O on their common-dimensional image, extended to E.

A rank-zero triple is constant. In rank one, the six original points lie on the same affine line because the common centroid and kernel determine that line. Any chart direction nonconstant on the line uniquely identifies the unordered triple. Thus a genuine collision has rank two and f maps onto E. If O were a coordinate permutation, that same permutation would identify the two triples on all u. Hence O is outside the six-element group of coordinate permutations on E.

For each chart direction u, some permutation π satisfies O f(u)=π f(u). When O and π have the same orientation on E, the only fixed point of π⁻¹O is zero. The three opposite-orientation permutations yield three reflection lines. The lines are different, since distinct permutations of the same orientation differ by a nonidentity rotation in E. All six dᵢ consequently belong to three inverse-image planes under f, each containing the same line K=ker(f).

There are only finitely many possible K. To see this, each of the three planes must contain a chart direction outside the other two; otherwise the prohibited two-plane cover would result. At least two planes are spanned by chart directions. Indeed, if one of the chart lines is K, each plane is spanned by that line and a direction exclusive to it. If none is K, the six exclusive labels split into three nonempty classes, none of size four, so at least two classes have size at least two. The six chart vectors are projectively distinct. Intersect two planes spanned by chart directions to recover K.

Fix K. All the L and R points lie in one affine plane perpendicular to K. Its integral normal direction can be chosen from a fixed finite list because K is an intersection of planes spanned by integer vectors. The [N,2N]³ box meets O(N) such offsets, since the integer dot product with this normal has O(N) possible values. Choose directions from the three distinct projection classes. Their restrictions to the physical plane are three distinct linear directions; after translating its origin we can write the three coordinates as a,b,αa+βb with αβ≠0. The first two coordinates determine the point, and each has O(N) possible values before the common translation.

In each of these three coordinates match the three left occurrences to the right occurrences by a permutation. A fixed left and right occurrence cannot match in two coordinates because the three coordinate pairs are independent on the plane and the two triples have no common point. Hence the three matchings together use every edge of the complete bipartite graph K₃,₃ on the two triples of occurrence labels. No two occurrences on the same side can be copies of the same physical point: any vertex opposite the two copies matches them in different coordinates, forcing that opposite vertex to equal them. This proves the six-distinct assertion even if repetitions had initially been allowed.

After labeling the right occurrences by the first matching and cyclically relabeling both sides, the second and third matchings are the two opposite 3-cycles. If the left points have coordinates (aᵢ,bᵢ), the right ones have (aᵢ,b_(i+1)), and the last matching imposes

    αaᵢ+βb_(i+1)=αa_(i−1)+βb_(i−1)   (indices modulo three).

Thus a₀,a₁,a₂ and a single initial b-value determine all the other coordinates: the three prescribed differences in b form a connected cycle. Each initial coordinate has O(N) possibilities. There are O(N⁴) trades per offset, proving O(N⁵) in total.

The exponent five actually occurs. The explicit ABBCCA switch in [the five-case construction](ContextFreeB3Sharp.md) has three common translation parameters and two independent z-differences after absorbing the third into translation. Alternatively the [exact rational classification](context_free_trade_spaces.js) ranks all 7,776 projection-permutation systems in nine free coordinates. Exactly 44 have a generically disjoint comparison, each of dimension five. A rational five-dimensional such space contains ≫N⁵ integral points in the box away from its finitely many proper equality subspaces: all systems include common translations, so a small relative neighborhood of the box midpoint lies inside the coordinate bounds on both sides. Each comparison has boundedly many labelings. [Classification and independent base-four enumeration](receipts/context-free-trade-spaces.json).

## Independent thinning and a single infinite image

Choose each of the ≍N³ parameter points in one box independently with probability p=c N^(−2/5). There are at most C N⁵ forbidden six-element point sets from the preceding count. Keep all sampled points and delete one point of each surviving forbidden set. The expected retained cardinality is at least pN³−C N⁵p⁶, which is ≫N^(13/5) for a sufficiently small fixed c>0. All genuine collisions involve six distinct vertices, so the surviving image is an ordinary B₃ set, including triples with repeated entries.

Apply the finite construction separately in [16ʲ,2·16ʲ]³ for every positive j. For the j-th box all markers lie between 6·16ʲ and 72·16ʲ+5, strictly below the next box's first possible marker. Thus the supports of the digit positions from different boxes are disjoint. A triple-sum equality splits by boxes. The digit total within a box counts six times its number of summands, so the two sides use equal numbers of summands there. The B₃ property within each chosen box gives equality of its two partial multisets (one or two summands also follow by padding inside that box). Their infinite union is therefore B₃.

Every completed box supplies ≫(16ʲ)^(13/5) elements below digit length 72·16ʲ+6, and the next length cutoff is only a factor of sixteen larger. This proves the stated lower bound for every sufficiently large X.
