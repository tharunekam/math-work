# A common pair pattern with one early, two middle and one late site per position

Let A be an ordinary integer B₃ set. Take disjoint finite site shells U,V,W with cardinalities u,v,w, v≥2, and assume U+V lies in an interval of length O(Y) while W+V−(U+V) lies in an interval of length O(Z). Translation of these intervals is allowed. Let H,s be positive integers with Y≥Hs and Y,Z≥1. There exist two translates of one pattern of at least

    c H u v² w/(Y Z)

positions, with offsets in sℤ having diameter <Hs. One copy lies in U+V, the other in V+W. At each retained position one uses one U site, two *different* V sites, and one W site. All of these sites over all retained positions are distinct. All labels in the two copies together have no nonzero differences in A−A, so adding an arbitrary point of the entire A to any of them gives a direct sum. The displacement between the two copies itself lies outside A−A.

Moreover, when the displayed mean is sufficiently large, summing over cells gives at least c H² (u v² w)^3/(Y² Z²) pairs of aligned three-point correspondences. For cubic scale choices Y≈v³, Z≈w³, this is c H²(u/w)^3. For example with u≈H^(9/25), v≈H^(2/5), w≈H^(11/25) the common pattern can have ≥c H^(2/25) positions, and the three-correspondence count is ≥c H^(44/25), for any s with Hs≤cY. Such ordered shell sizes occur geometrically in a bounded-cubic row after choosing sufficiently wide annuli.

## The canonical translations are removed exactly

Use all items (p=a+b,q=b′+c), with a∈U, b,b′∈V and c∈W. The proper ordinary pair representations are unique by B₂. Group by Δ=q−p and the residue and physical half-open bin of width Hs of p. There are O(Y Z/H) cells. Discard b=b′, at cost exactly uvw out of uv²w items. These are precisely the items with Δ a site gap. Indeed, differences of two pair labels which are site gaps require the pairs to have a common endpoint, and the two other endpoints are the unique oriented sites giving the gap. This follows by moving the given gap sites across and applying B₃ to the two resulting triples. The only possible common endpoint of our two pairs is in V. The labels cannot be equal since U and W are disjoint.

In a remaining cell any different items i,j have d=p_i−p_j=q_i−q_j≠0. If d were a site gap x−y, the two changed sites x,y would occur in both copies; by the preceding exact rule these sites must belong to (U∪V)∩(V∪W)=V. Then b_i=x=b′_i and b_j=y=b′_j, contrary to the deletion. Thus d is never a site gap, and the pairs in each individual copy have disjoint site supports.

Across copies, a remaining conflict or a global site-gap difference between p_i and q_j is equivalent to b_i=b′_j. (Their distinct early and late endpoints prohibit equality of the labels themselves.) The b_i are distinct in their own copy, as are the b′_j. Draw an arrow i→j if these middle sites agree. There are no loops, each position has indegree and outdegree at most one, and the underlying graph has maximum degree at most two. Greedy independent-set selection retains ≥one third of every cell and removes all cross-copy conflicts. The selected positions give the full direct-sum and distinctness statements. The remaining total is at least uv²w/6, yielding the size bound by averaging. When the mean diverges, discard cells of bounded occupancy and apply the cubic mean inequality to obtain the triple count. The arguments apply verbatim to arbitrary choices of three shell subsets.

Only repetitions inside actual A are used for the exclusion. Unlike counting two copies from two disjoint pure pair pools, one cannot simply assume the two middle slots give globally disjoint supports. The deletion of site-gap translations and the degree-two selection are the additional three-shell steps.

For reference, if one tries to impose the super-H signed-shadow exclusion by subtracting O(K) arbitrary labels as in [PairPatternsInSiteHoles.md](PairPatternsInSiteHoles.md), this argument need not survive: in the expanding-mean regime H u/(v w²)≫1 with u≤v≤w, one has uv≤w²≪H. The entire early mixed pair pool may contain fewer than K labels. A stronger localization hypothesis is needed for that particular extension.
