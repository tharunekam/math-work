# The smallest terminal rise with arbitrarily deep right geodesic exposure

Write Q=PSL₂(ℤ), s for the usual rotation and t for the upper unit shear. Use the three distinct right marks s,t,t⁻¹. There is a **fixed** set F of 13 integral projective matrices with exactly 12 right neighbors outside it. For every x∈Q some right mark z satisfies

    dist(xz,F) = dist(x,F)+1.

Here dist is the undirected graph distance *to the set*, so this notation is symmetric in its two inputs. Consequently for every integer R≥2 the finite-support height h_R(x)=max(0,R−dist(x,F)) has an adjacent right predecessor at every positive site, is 1-Lipschitz on every marked right edge, and has terminal and penultimate populations 13 and 12. Thus no finite or infinite right predecessor horizon, by itself, can prove the odd-level terminal descent. The same example works on the genuine physical congruence groups as below. It concerns artificial distance-to-a-set heights, not the registered length from the identity.

Previous W248 finite two-sided terminal classifications already found small one-sided deficient sets, including size thirteen as a threshold. Here the same single, displayed thirteen-site obstruction survives arbitrarily long actual right descent, with an infinite-depth proof, explicit congruence transfer, and a fixed-point minimum computation covering all auxiliary heights.

## The physical set and proof at infinite depth

Use the sign representative with first nonzero entry positive and order entries (a,b,c,d). The thirteen matrices are

    1 0 -1 1
    1 -1 -1 2
    1 1 -2 -1
    1 0 -2 1
    0 1 -1 -2
    1 1 -1 0
    1 -2 0 1
    2 1 -1 0
    3 -2 -1 1
    3 1 -1 0
    1 -3 0 1
    2 -1 -1 1
    1 2 -1 -1

Their twelve exterior right neighbors are

    0 1 -1 -1
    1 -2 -1 3
    1 2 -2 -3
    1 -1 -2 3
    0 1 -1 -3
    1 -1 0 1
    2 3 -1 -1
    3 -5 -1 2
    3 4 -1 -1
    1 -4 0 1
    2 -3 -1 2
    1 3 -1 -2

Every listed matrix has determinant one. Multiplying x=(a,b,c,d) by s,t,t⁻¹ gives the sign classes of (b,−a,d,−c), (a,a+b,c,c+d), and (a,b−a,c,d−c). The companion verifier applies these literal formulas. The first nine shells about F are 13,12,21,31,52,83,135,218,353.

We use the usual tree of native hexagons in the integral marked graph. Its faces are the cycles (st)^3 and (st⁻¹)^3; every rotation edge belongs to two neighboring faces, and translation edges belong to a unique face. The dual is trivalent and is a tree: equivalently use Q=C₂*C₃ with involution s and order-three generator st. Its Bass–Serre tree contracted at the valence-two vertices has its trivalent nodes indexed by C₃ cosets and its edges indexed by C₂ cosets (identify edge ends by s); the cyclic triple around a node gives the six physical states of a native face. More explicitly C₃ cosets label a chosen orientation of each actual native face. The two descriptions agree as (s t⁻¹) is the s-conjugate of (s t)⁻¹.

Choose a root rotation pair a=I,b=s. To describe a rooted half of the tree, take e=1 and put a₁=b t^e, a₂=(a₁ s)t^e. The following two rotation pairs are (a₁,a₁s) and (a₂,a₂s). Call their edge paths 0 and 1. Continue recursively with the opposite sign e, each time assigning the represented matrix to the first end and its right s-neighbor to the second end. The face string uses b, a₁, a₁s, a₂, a₂s, a in succession. This lists both forward branches at each node. Take the nine face nodes with paths empty,0,00,01,1,10,100,101,11. The nineteen rotation edges incident to this connected subtree contribute 38 distinct physical vertices, including all of F. In that 38-vertex list the populations at actual right distances 0,1,2,3 are 13,12,12,1. Every one has a right neighbor one step further from F. A literal multisource BFS to radius four certifies both claims; the verifier also prints the larger shell totals above.

For any physical vertex x outside those 38, the dual edge carrying the pair {x,xs} separates the nine faces from a forward half-tree. Move from x along the unique translation edge in its forward face to y. All paths from F to y visit x or xs. Reaching y after visiting x costs at least one further mark. Reaching it from xs costs at least two, since the integral graph has no triangle and y differs from xs and x. As dist(xs,F)≥dist(x,F)−1, both routes cost ≥dist(x,F)+1, and the forward translation gives equality. This also proves all positive heights h_R have an actual predecessor all the way to zero.

## Congruence transfer and the necessary missing ingredient

For any n>6·2^R, reduction into SL₂(ℤ/n)/{±I} is injective on the physical integral R-neighborhood of F. Every entry of such a word has absolute value ≤3·2^R. A modular equality, after one common sign adjustment, has differences bounded by 6·2^R<n and forces integral equality. The modular neighborhood is exactly the reduction of the integral one, by spelling a shortest path from some F point. Thus for k<R all sites of modular distance k from F have a next site of distance k+1. The right 1-Lipschitz height max(0,R−dist(·,F mod n)) on the genuine marked quotient has the same terminal 13 and penultimate 12 and has right predecessors at every positive height. Pulling back under the signed double cover gives **26 true signed matrix sites** at its maximum and **24** one below, with the registered four right generators. This holds at every such level, odd or even. On even levels this artificial assignment can have horizontal edges; the genuine rooted length there has an additional bipartite grading. This example also does not impose an identity-rooted distance with a unique zero.

For instance the top matrix (1,0,−1,1) is taken by a *left* rotation to the sign class (1,−1,1,0), of right distance four from F. For every R≥2 the height difference exceeds one in the integral graph, and likewise in the above congruence range (a modular word of length ≤1 would identify two bounded integral matrices). This identifies a concrete bilateral constraint of the actual rooted length which fails here.

## Sharp minimum, including arbitrary right-only height rules

Consider any finitely supported nonnegative integer height on the integral cubic graph whose adjacent differences are at most one, with a right predecessor of height one smaller at each positive site. If its maximum is at least 3, a strict rise from the penultimate population to the terminal population requires at least **13** terminal sites. For a maximum ≥3 truncate at the top three steps to heights 0,1,2,3. The full pair of top counts is preserved. We establish the finite optimization for heights 0…3 with at most 14 top sites and at most 14 penultimate sites. This includes every counterexample at top size ≤13.

On an incoming rotation pair use labels a,b, two Booleans u,v recording whether these endpoints already have a predecessor via their mate or forward-face translation (a zero label counts as satisfied), and f the number of top sites in the attached half-tree, including the pair. For this state keep the minimum number y of penultimate sites. Start from the all-zero exterior. At a face let the two child pairs have labels (a₁,b₁),(a₂,b₂). Its three translation edges are b−a₁, b₁−a₂ and b₂−a. Require adjacent labels to differ by at most one, including the parent rotation a−b. For each child endpoint whose recorded test is false, require its new translation neighbor to supply a label one smaller. Compute the two parent Booleans on its mate and respective new translation. Add the two child top/penultimate totals and the respective contributions of a,b. Discard totals above 14. Keeping the smallest y at a fixed state loses no minimum because the continuation sees only a,b,u,v,f and adds nonnegative costs.

The recurrence attains its fixed table after nine iterations at R=3, with 328 distinct states. It includes every finite-support configuration: choose an incoming rotation edge outside the support with all its support on the far side, then restrict to a finite tree there with zero exterior. Close the computed root by the zero exterior (both root labels ≤1). Conversely every accepted finite assembly defines such a physical height. For top sizes 1 through 14 respectively, its exact minimum penultimate populations are

    3, 4, 5, 6, 6, 6, 8, 8, 9, 10, 11, 12, 12, 13.

The first strict deficiency is 13 versus 12. The explicit F above realizes that minimum at **every** greater exposure depth, including arbitrarily large actual principal quotients after transfer. The calculation uses only the right-marked integral graph. The original signed rooted conjecture remains open.
