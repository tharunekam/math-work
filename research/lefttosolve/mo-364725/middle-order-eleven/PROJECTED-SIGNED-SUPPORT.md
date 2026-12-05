# A signed-support test for the actual apex completion and the twelve-column middle case

Let X be a finite integral-acyclic pure-dimensional or nonpure four-complex on ten ground vertices, of dimension four. Fix a vertex a and peel any globally free nonapex old top simplices, keeping the same apex for restoration, until no such peel remains. Write F for the b remaining nonapex five-sets and m for the number of occupied nonapex tetrahedra left after excluding all bases of old apex tops. Project the old top boundaries onto nonapex rows, pivot the unique unit columns of the apex tops, and call the remaining physical matrix A. Each of its m rows has degree at least two: a retained row with one nonapex cofacet is a globally free tetrahedron of that nonapex facet. The matrix stays injective modulo two. Restoring the apex columns by their distinct singletons and the peeled nonapex columns by their genuine private rows turns an A unit into a physical same-apex completion.

If b≤12 this method always gives an actual fixed-apex unit. The case b≤11 and the active rank m−b≤10 are the checked middle-boundary results at 8d0af631f558763176ca41233806c67b9a838597 and 63cc0141bf382c6947d7c5a8990752890bda259d. When b=12 and m≥23, the following argument closes the complementary regime.

## Simultaneous physical lifts

Build an ordinary graph on F by joining the two columns of each retained degree-two row. For any union W of its components, let O_W be the binary (mod-two) boundary of the literal nonapex top chain W on the nine nonapex vertices, before deleting any rows or bases. On each retained row of degree d, subtract from d the two parity values of its incidences on W and on F−W. If d=2, the row's two entries belong to the same component, so the result is two. For d≥3, the result is an even number at least two (for d=3 exactly one parity is odd). Every other row gives a nonnegative result. Consequently

    |O_W| + |O_(F−W)| ≤ 5b−2m.

These are actual binary tetrahedral cycles. Suppose for every W each cycle O_W admits an integral signing z_W supported exactly on its odd tetrahedra, of magnitude one on each, possibly by different choices for different W. The original acyclic complex contains that cycle, so it has an integral top filling. By mod-two injectivity its mod-two top coefficients are exactly the indicators of W (zero also on all old apex tops). On each ordinary retained edge its signed boundary is zero, since both incidences are in W or both outside. In particular W=F gives odd coefficients everywhere in F and forces all ordinary components to be balanced. Fix signed gauges by ordinary spanning tree row pivots. A filling with zero boundary on the tree rows then has one signed constant coefficient in each component. Let H be the resulting matrix on those c constants, retaining the other physical rows. It has rank c mod two.

Choose any c retained rows I giving full mod-two rank on these columns. For each coordinate e_j of the row window choose W so that H·1_W restricts to e_j modulo two. The literal integral filling of z_W on the row window is exactly ±e_j, because it vanishes on each even entry and is a unit on each odd one. Old apex top columns have zero entries on this entire eligible row window. Thus H restricted to I is surjective on the integral lattice, with determinant ±1. The chosen physical rows together with the ordinary tree rows give an actual unit. No auxiliary change of basis on the row window is needed. In the regime b=12, m≥23, all the needed signed cycles have at most fourteen tetrahedra by the displayed inequality.

## Nine points, fourteen tetrahedra

Every binary tetrahedral cycle on at most nine points of weight at most fourteen has an integral ±1 signing on exactly its support. The exhaustive code is SignedTetraFourteen.cpp at 14d560777447984bd01d0d7b8ddf9d247a876477. Pad the ground to nine points and choose an apex of highest facet degree in a nonzero cycle O of weight w. The g tetrahedra away from this apex satisfy 9g≤5w by averaging their avoided vertices, so 1≤g≤7. Their binary boundary determines all tetrahedra through the apex by the cone identity for cycles. Relabel one of those g tetrahedra on the eight nonapex points to the first four points. The code exhausts every remaining sorted choice out of the 70 possible base tetrahedra. A partial boundary with more than 14−g+4·(remaining choices) triangles cannot attain the weight cutoff. For every qualifying set Q it tries all 2^(g−1) orientations (fixing one global sign) until its integral boundary has only 0,1,−1 entries. These entries necessarily occur on precisely the odd triangles. Subtract the oriented cone over this integer boundary from Q to obtain the required same-support integral tetrahedral cycle. The zero cycle lifts tautologically.

Run g++ -std=c++20 -O3 -Wall -Wextra -Werror SignedTetraFourteen.cpp -o SignedTetraFourteen, then ./SignedTetraFourteen. Complete exit-zero stdout, giving weight, qualifying base presentations and passing signings, was

    terminal cone bases (including nonqualifying) 3485907
    5 1 1
    8 32 32
    9 24 24
    10 53 53
    11 456 456
    12 1224 1224
    13 6288 6288
    14 8944 8944

Counts may include labeled repetitions. The covering argument does not assume each cycle occurs uniquely.

## A gain for thirteen nonapex columns

When b=13, m≥24, the two-color bound is seventeen. Every nonempty component union has nonzero boundary since F is an independent family of binary full top columns, and that boundary has at least five tetrahedra. If the ordinary graph has at least two components, every nonempty proper union has boundary size at most twelve and hence the required signed lift. Taking each individual component forces all components balanced, even without assuming a signed lift for the whole union. In a chosen binary-invertible c-row window, all target singletons come from proper unions except possibly one whose preimage is the whole union. If that exception occurs for coordinate j, choose i distinct from j. The targets e_i and e_i+e_j both have nonempty proper preimages. Their signed lifts give ±e_i and ±e_i±e_j, again generating e_j integrally. This proves the thirteen-column case whenever the ordinary graph is disconnected. A hypothetical connected residual also succeeds whenever its full odd boundary admits a signed lift, by the one-component argument. The remaining connected case with an unsigned odd support above the tested cutoff is not settled by this note.

These are actual positive fixed-apex results for the original inputs. The general same-ground extension problem remains open.