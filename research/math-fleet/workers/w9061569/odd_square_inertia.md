# Odd-square completion defects require both inertia indices at least two

G23 W9061569 continuation of odd_square_completion_defect.md and odd_square_rank_two.md. This is an actual-graph obstruction under the high-mean odd-square saturation hypotheses of those notes. W103's rounded-cut reduction is used with its existing attribution. It does not prove the unrestricted Ramsey root.

Let D=2a+1 and suppose the saturated high-mean graph exists. Retain the exact data C, H, M, E=E_C, X, R from odd_square_completion_defect.md. In particular E is nonzero, hollow, symmetric, integral, XE=0; every column of X has at least a ones, and distinct columns have inner product at most one. A negative E_ij implies zero original codegree, so X columns i,j have disjoint support. Every C vertex carries a two-element label set from M (R column), and each of the D+1 labels occurs D-2 times. E_ij>0 implies intersecting labels; E_ij=0 for distinct i,j implies distinct labels.

## 1. Exact orthogonality of every high-neighborhood block

For a high vertex h, write T for its C-neighbors. Since XE=0, for every i in T the sum of E_ij over j in T is zero. Every summand is nonnegative: distinct members share h as an original neighbor, so cannot be a negative E pair. Thus every entry of E[T,T] vanishes. More strongly, the sum of the full E rows indexed by T is zero.

This uses the actual nonnegative original-codegree restriction, not just a dimension or PSD condition.

## 2. A principal-minor certificate for two independent zero-adjacent rows

Suppose i,j are supported rows with E_ij=0 and the full rows E_i,E_j linearly independent over the reals. Then some columns k,l give a nonsingular 2 by 2 matrix U = [[E_ik,E_il],[E_jk,E_jl]]. Neither k nor l is i or j, and k!=l. The principal 4 by 4 submatrix on i,j,k,l is [[0,U],[U^T,V]]. Its determinant is det(U)^2>0, and its inertia is (2,2): its quadratic form is 2 x^T U y + y^T V y, which becomes 2 x'^T U y after the invertible substitution x'=x+(1/2)U^{-T}V y. Therefore the full E has at least two strictly positive and two strictly negative eigenvalues by restriction of the quadratic form.

It suffices to force such i,j. Assume to the contrary that all supported zero-adjacent pairs have proportional rows. Partition nonzero E rows into classes of proportionality. Since E is symmetric and hollow, two rows in the same class have zero mutual entry, and by assumption distinct classes have only nonzero cross entries. Within each class choose one representative row and split the rows by positive/negative proportionality coefficients. Every high neighbor of a supported vertex i has only supported neighbors from the same class (section 1), and the row-sum cancellation forces at least one vertex with the opposite coefficient sign. Its a or more high neighbors require distinct such vertices because two distinct C vertices have at most one common high neighbor. Applying this also to a vertex with the opposite sign shows that BOTH sign groups in each class have at least a members. There are at least two classes because E is nonzero. The signs of cross entries between groups are constant and reverse when either coefficient sign is reversed.

## 3. Exclude this structure for D>=9

Take two classes, and orient their representatives so the two positive groups have positive mutual entries. Their label families each contain at least a>=4 distinct two-element sets (within a class E_ij=0) and are cross-intersecting. The elementary two-family lemma in odd_square_rank_two.md forces a common label in both families. This label would occur at least 2a=D-1 times, exceeding its capacity D-2. This proves inertia(E) has both indices >=2, hence rank(E)>=4, for D>=9, and is stronger than merely excluding rank three.

## 4. Exclude rank three for D=5 and D=7

If rank E=3, every zero-adjacent supported pair is proportional by section 2. There must be at least three proportionality classes (otherwise their rows span at most two dimensions). Each contains at least 2a vertices. For D=5, |C|=9<3*4, contradiction.

For D=7, a=3 and |M|=8. Select three classes. The product of the signs of their three cross entries is invariant under flipping representatives. If the product is negative, orient them so all three cross signs are negative. Each positive-coefficient group contains >=3 distinct two-element label sets, requiring at least three different labels. Negative mutual entries force pairwise disjoint label unions. This needs >=9 labels, impossible.

If the product is positive, orient so all three cross signs are positive. There are three pairwise cross-intersecting families of >=3 DISTINCT pairs. We claim a label must occur at least six times in the three families.

If one family contains disjoint pairs ab and cd, each member of the second family is one of ac,ad,bc,bd. If all four occur, only ab or cd hit all four, contradicting the size of the first family. If exactly three occur, relabel so these are ac,ad,bc. The only two-element sets hitting all three are ab,cd,ac (no outside label is possible because those three pairs have empty common intersection). The first family must consist of these three. The union of first and second has five distinct pairs on four labels. A pair hitting all five must lie on those four labels (it hits the disjoint ab,cd), and its complement must be the sole missing pair bd. Thus the third family has at most one member, impossible.

Otherwise each family is internally intersecting. The first is either a triangle (three pairs) or a star (>=3 distinct leaves). In the triangle case every pair hitting all three is one of those three, so the other two families coincide with the triangle, giving six occurrences of each label. In the star case any pair hitting all the first family's >=3 pairs must contain its center, giving at least nine occurrences of the center across the families. Both violate label capacity D-2=5. Hence rank three is impossible also at D=7.

D=3 was excluded by the earlier support theorem. The earlier rank-two arguments handle D=5,7. Consequently at every possible D the saturated candidate needs rank(E)>=4 and nullity(X)>=4; at D>=9 its defect has at least two positive and two negative eigenvalues. At D=5 or 7 the new result excludes rank three, but does not claim the stronger inertia conclusion for rank >=4. No full saturated witness is known. No universal forbidden-order or comprehensive novelty claim.

## 5. Stronger local certificate and a rank-dependent upper support bound

Let w=min(n_+(E),n_-(E)), counting strictly positive and negative eigenvalues. For any high h, put T_h=N(h) intersect C and r_h=rank E[T_h,:]. The argument in section 2 generalizes: choose r_h independent rows of E[T_h,:], and r_h columns giving a nonsingular cross block U. These columns lie outside T_h since E[T_h,T_h]=0. The resulting principal 2r_h block [[0,U],[U^T,V]] has r_h eigenvalues of each sign by the same quadratic-form substitution. Thus r_h<=w.

In fact some high h must have r_h>=2, at EVERY possible odd D. Suppose instead all r_h<=1. Each high neighbor of a supported i then contains only supported rows proportional to E_i, and their sum vanishes. The same distinct-opposite-neighbor argument forces every proportionality class to have at least a vertices of each sign, without requiring that all globally zero-adjacent pairs be proportional. For D>=9 choose any two classes having a nonzero mutual entry (some exist as E!=0), orient signs so positive groups cross positively, and the two-family label contradiction from section 3 applies. At D=5 or 7, the cardinality bound floor(|C|/(2a)) is respectively 2 or 3, so E would have rank at most 2 or 3, contradicting the previous rank-two and new rank-three exclusions. Hence an actual high vertex contains two independent zero-adjacent defect rows. The inertia conclusion n_+,n_- >=2 consequently holds at ALL remaining D, not only D>=9. Its high neighborhood has at least three supported C vertices because its nonzero rows sum to zero.

There is also an exact complementary upper support bound. Each high-neighborhood T_h has pairwise disjoint label sets: any distinct i,j in T_h have L_ij=0 (shared high neighbor) and E_ij=0 by section 1, so R-column inner product is zero. For every column j of E[T_h,:], the sum of its positive entries is therefore at most the two labels of j, hence at most 2. The sum of the negative entries is the opposite by XE=0, and every negative entry is -1. The column has at most four nonzero coordinates (at most two positive and at most two negative). Choose r_h columns forming a basis of E[T_h,:]. Their union of supports includes every nonzero row, giving

    |T_h intersect Z| <= 4 r_h <= 4w.

Sum over all high h. Every supported C vertex has at least a high neighbors, and |H|=aD. Consequently

    a |Z| <= sum_h |T_h intersect Z| <= 4w aD,
    |Z| <= 4wD.

This is complementary to the prior lower bound |Z|>=D+ceil(a/4), and restricts bounded-inertia witnesses to linear support. In particular w=2 forces at most 8 supported low neighbors per high vertex and at most 8D supported low vertices globally.

Call a middle label heavy if it occurs on at least ceil((a+2)/2) supported vertices. Each supported vertex i has >=a distinct positive neighbors by the earlier high-cover argument, and every such neighbor shares one of its two labels. If the two supported label counts are z_b,z_c, then z_b+z_c-2>=a, so at least one label of i is heavy. Since the total of the supported label counts is 2|Z|, the number b of heavy labels satisfies

    b ceil((a+2)/2) <= 2|Z| <= 8wD,
    b <= 16wD/(a+2) < 32w.

Thus all supported rows meet a set of at most 32w-1 middle labels. For w=2, at most 63 middle labels cover the entire defect support. This conclusion is necessary for actual saturated graphs; it neither excludes all rank-four patterns nor proves the root.
