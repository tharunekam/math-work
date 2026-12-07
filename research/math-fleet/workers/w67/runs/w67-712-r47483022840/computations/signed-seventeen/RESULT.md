# Every seventeen-point directed template has signed score at most 379

An ordinary triple has weight +1. A triple containing an outgoing fork has weight 0. A missing triple with no fork has weight −1. An outgoing fork is a point sending arcs to both of the other points. Between two points at most one of the two arcs is present, and every four points have at least one missing ordinary triple. Write F for the sum of the triple weights. The established twelve-point bound F≤124 and successive integer deletion averages give F≤161,204,255,313,380 at orders thirteen through seventeen.

Suppose F=380 on seventeen points. Write sᵢ=313−F(−i). The sᵢ are nonnegative integers with sum 17·313−14·380=1. Exactly one point is exceptional with s=1. Call the other sixteen points regular. The signed degree of i is 67+sᵢ. Put Tᵢⱼ=255−F(−i,−j) for distinct points. Summing the fifteen-point deficits inside the sixteen-point deletion gives

    Σⱼ Tᵢⱼ = 16·255−13(313−sᵢ) = 11+13sᵢ.

Inclusion and exclusion gives the signed codegree of i,j as 9+sᵢ+sⱼ−Tᵢⱼ. If a triple on regular points has weight x, its deletion therefore has score 206−ΣT−x. If one of its pairs has T=0, the fifteen-point complement of that pair has score 255. Its fifteen fourteen-point deletions all have score 204 because 12·255=15·204. The triple weight is consequently x=2−ΣT. On any four or five regular points, the thirteen- and twelve-point ceilings similarly yield

    Σpairs T + Σtriples x ≥ 5 on four points,
    Σpairs T + Σtriples x ≥ 11 on five points.

Indeed the corresponding deletion scores equal 166−ΣT−Σx and 135−ΣT−Σx.

Form a simple graph A on the regular points by joining pairs with T=0. It is triangle-free, since a triangle would have weight 2. Consider any four-cycle of A and denote its opposite-pair deficits by p and q. Triangle-freeness gives p,q≥1. Its triple weights are 2−p,2−p,2−q,2−q. The four-point inequality gives p+q≤3. If p=q=1 then all four triples are ordinary, contradicting tetrahedron-freeness. Hence the two diagonals have deficits 1 and 2 in either order. This conclusion uses no upper bound on an individual pair deficit.

Every deficit on a regular pair is at most two. To see this, suppose Tᵢⱼ≥3. Vertex i has at least four regular zero-neighbours, since its row of sixteen deficits has sum eleven and at most one neighbour is exceptional. For each such neighbour k the identity x=2−Tᵢⱼ−Tⱼₖ and x≥−1 force Tᵢⱼ=3 and Tⱼₖ=0. Two of these neighbours and i,j form an A-four-cycle whose diagonal has deficit 3. This contradicts the diagonal rule.

Let B consist of regular pairs with deficit 2. For a regular vertex i with exceptional-point deficit tᵢ, its row-sum identity becomes d_A(i)=4+d_B(i)+tᵢ. The exceptional row gives Σtᵢ=24. Summing over the sixteen regular vertices yields e(A)=44+e(B).

A pair rs in B has at most three common A-neighbours. Suppose four such points form a set W. The diagonal rule makes every pair of W have deficit 1. For u,v∈W distinct, the triple ruv and the triple suv are ordinary. The triple rsu has a fork. For three distinct u,v,w∈W, apply the five-point inequality to r,s,u,v,w. Their pair deficits sum to 5. Six triples consisting of one of r,s and two of the other three points are ordinary, and the three triples consisting of r,s and one of those points have weight zero. The remaining triple uvw has weight at least zero. Its weight cannot be +1 because r,u,v,w would form an ordinary tetrahedron. Thus every triple on W contains a fork.

Each of r and s can send to at most one point in W, since its triples with two points of W are ordinary. If a point w fails to send to both r and s, the fork on rsw must originate at whichever one of r,s sends to the other. At most one such source exists, and it sends to at most one w. At least three of the four points of W therefore send to both r and s. Each of these three cannot send to any other member of W, since that would give a fork on an ordinary triple with r. Their own triple consequently has no fork, a contradiction.

Let C denote the number of four-cycles and put e=e(A). Each four-cycle has one diagonal in B, and a B pair with k common A-neighbours contributes exactly choose(k,2) four-cycles. Hence C≤3e(B)=3(e−44).

The number P of two-edge paths with unordered endpoints is Σᵢ choose(dᵢ,2)≥5Σᵢ dᵢ−15·16=10e−240. All endpoints are nonadjacent. If k is the number of common neighbours of a nonedge, then summing choose(k,2) over the 120−e nonedges counts each four-cycle twice. Since choose(k,2)≥2k−3, this gives 2C≥2P−3(120−e)≥23e−840. Combining the two bounds on C yields 17e≤576, incompatible with e≥44. Therefore the order-seventeen signed ceiling is 379.

An independent numerical check uses Mantel's inequality e≤64, hence C≤60. From e≥44 the two-edge paths number at least 200 and have at most 76 possible pairs of endpoints. The same nonedge count gives C≥86.
