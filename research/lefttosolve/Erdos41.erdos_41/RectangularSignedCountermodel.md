# A six-distinct obstruction invisible to every rectangular signed-capacity test

Let A be Sidon, and let E be any finite family of directed pairs a→b of distinct sites. Because nonzero differences have unique representations, giving E is equivalent to choosing a subset of represented signed offsets. For any finite F⊂A consider the proper records

    R(F,E)={(z,a,b): z∈F, (a,b)∈E, z≠a},    L(z,a,b)=z+b−a.

An ordinary B₃ row satisfies |R(F,E)|≤2|L(R(F,E))| for all such rectangular choices, since each label determines the negative site and the two positive sites up to interchange. This is the full rectangular inequality on the actual proper image. It implies the weaker product estimates using a containing interval or sumset.

There exists an **infinite integer Sidon set** satisfying this strongest rectangular inequality for every F,E, with infinitely many six-distinct equal three-sums. It can have arbitrarily long growing finite prefixes with that property. This construction has zero lower cubic density. A separate [coefficient-two Sidon construction](CubicSidonMatchingCountermodel.md) passes all translated per-center *interval moment* tests but fails the stronger free-anchor product. These two obstructions resolve different implications; a single critical-density row satisfying every full rectangular inequality has not been constructed here.

**The finite block.** Set P={0,1,3,9,27,38}. Its 30 directed nonzero differences are distinct, and 0+1+38=3+9+27. In the rectangle with F={0,1,3,9} and offsets {−26,−27,−29,−35}, the four diagonal records generating −26 are

    0+(1−27),   1+(0−27),   3+(9−38),   9+(3−38).

The other twelve entries in that same rectangle have twelve distinct singleton labels. Thus sixteen proper inputs occupy thirteen labels, despite a four-element fiber at the diagonal. Choosing a different singleton anchor for each of those four edges would isolate that fiber; the resulting choice is not a rectangle.

The [finite verifier](verify_rectangular_signed_countermodel.js) certifies *all* rectangles, not just this example. For every one of the 63 nonempty anchor masks, give each of the 30 edge nodes a demand equal to its number of proper anchors. Its allowed labels are exactly the outputs of those anchors. Place two slots at each label. Replicate the edge node by its demand and find an injective bipartite matching for all the copies. The program independently checks the slot assignments for distinctness and allowed membership. For any subset E of edge nodes, all its occupied slots therefore lie in its actual image, proving its rectangular inequality. The [receipt](receipts/rectangular-signed-countermodel.json) covers 4,800 matched demand copies and 67,645,734,849 nonempty rectangular choices. A copy may use another allowed label of the same edge; restricting the record family further inside each edge would invalidate that inference. This is exactly the difference between the rectangular hypothesis and true pointwise signed-triple uniqueness.

**An infinite integer row.** Take

    A=⋃_(n≥0) {(128+p)·1024^n : p∈P}.

In any sum of at most three sites there is no carry. The physical digit at index n also determines its site count, since the intervals [128k,166k] for k=0,1,2,3 are disjoint. An equality of two-sums fixes the counts and within-block sums. Since P is Sidon, this makes A Sidon. An equality of three-sums involving at least two blocks has at most two summands in each block, giving the same conclusion. Therefore every nontrivial three-sum collision is wholly contained in one block.

Suppose two proper records have equal signed label. Cross addition gives equal three-sums. If that equality is trivial as a multiset, its proper reductions imply the same negative site and the same unordered positive pair. Otherwise all sites in the two records lie in one block. In particular the labels of fully internal records in a given block cannot coincide with any proper record outside that block; labels of mixed records have multiplicity at most two.

For arbitrary finite F,E, the records wholly inside block n form exactly the rectangle using F∩P_n and the edges of E internal to P_n, with the same proper-anchor exclusion. Its cardinal inequality follows by translating and rescaling the finite certificate. Its signed image is disjoint from all the other blocks and from mixed records; the mixed image has multiplicity at most two pointwise. Summing gives the desired exact rectangular bound on A. Each block carries the six-distinct collision above, completing the assertion.
