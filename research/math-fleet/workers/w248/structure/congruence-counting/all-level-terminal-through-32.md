# Every signed terminal rank of size at most 32 descends from its predecessor

For **every modulus n≥4** the original signed S,T sphere counts satisfy

    g_D ≤ 32  ⇒  g_{D−1} ≥ g_D.

This includes mixed unpaired negative translations, all composite levels, and all coordinate types. The previous all-level-terminal-through-24.md proves the result through 24 and proves the mixed case through 32 above n=20,000. Here the mixed conclusion is extended down to n=1025 and the remaining purely antipodally paired cases are closed by classifying all small right-neighborhood configurations that could fail. The existing actual full signed census supplies the finite base, with 904 of the 1,021 moduli 4,…,1024 meeting the 32-point bound. The exceptional original level n=3 finishes 9,10. Larger terminal populations and other rank positions are not settled by this theorem.

## Mixed signs: an effective bound for the two pure components

The earlier three-step height argument applies to every 2p+s≤32 with s=2 or 4 provided its two reflected pure components are disjoint. A connecting word of length ≤32 would reduce to ±Tᵏ with |k|ₙ>32. For n≥1025 the lower estimate on both unpaired magnitudes uses the same elementary volume argument, now through **radius 18**: the group order is ≥n³/2 whereas the degree-four bound through 17 is 1+2(3¹⁷−1)<n³/2. Thus D≥18, and in fact D≥19 at n≥1025 by the **projective degree-three** bound: Q has at least n³/4 points and its radius-18 ball has at most 1+3(2¹⁸−1) vertices, so the signed diameter is at least 19. The positive and negative absolute exponents sum to at least 2D−4≥34 and to at most 0.93n by the preceding explicit pure translation shortcut. Their sum is therefore more than 32 away from 0 mod n.

It remains to exclude such a short word, improving the cruder large-n trace estimate. Lift it integrally with sign chosen so W≡Tᵏ. It has operator norm at most α³³<19088, α=((3+√13)/2)^(1/4). Write W=(a,b;c,d). If c=0 it is a signed integral translation of exponent at most 32 in magnitude by the free-product syllable bound. Otherwise, after conjugation by diag(1,−1) if necessary, c=nz>0. Then n≤19088 and

    a=1+nx,  d=1+ny,  b=(x+y+nxy)/z,  |b|ₙ>32.

The bounded integer loops in the replay enumerate all candidates satisfying the four entry bounds and determinant one. There are 718,912 modulus/matrix occurrences. Each such matrix has positive shear length at least **70** after left and right integral rotations and a harmless central sign. To check it, choose among W, Ws, sW, sWs a nonnegative signed matrix. In the nonnegative determinant-one monoid, repeatedly subtract the smaller row from the larger, using the largest admissible multiple. This is its unique expression in the positive upper and lower unit shears. Those two shears in C₂*C₃ have reduced syllable words sr and sr⁻¹, respectively, with r=st. Thus a positive shear word of length h has exactly 2h free-product syllables. Left and right multiplication by s removes at most two syllables in total, while one marked letter contributes at most two. The original marked length is therefore ≥h−1≥69. This contradicts the stipulated 32. All branches are elementary integer tests; no sampling and no modular BFS above the base range is involved.

## Paired populations: every right-neighborhood deficit is ruled out by a left move

Let s=0 so there are q=m/2 projective locations A at true projective distance D, each occupied with both physical signs. We need |N_bilateral[A]|≥2q. For q≤12 this follows from the earlier exact three-step height table. For 13≤q≤16, if there is more than one right-distance-two component, sum the closed right neighborhoods using the paired height table M(k,0)/2 over the component sizes. The exact partition check gives ≥2q. For a single connected component the systole is greater than 2q at n≥1025, so its marked right neighborhood lifts without loss to an integral shape Y in Γ. Use a left anchor g so the physical set has the form gY. The closed right neighborhood is gN with N=Y{1,s,t,t⁻¹}. If |N|≥2q we are done.

Otherwise there are very few possible shapes. Each y∈Y has at least one neighbor outside Y because it admits a shortest first step toward the identity in the physical quotient. In the cubic marked integral graph every selected point therefore has at most two selected neighbors. The three-step descent actually provides the stronger condition

    for every y∈Y there exists z at distance 3 from y with dist(z,Y)=3.

This condition passes to any chosen integral lift by the distance lower bound in the quotient. The replay enumerates **all** rooted candidates with the first condition and with |N|<2q, and checks the stronger condition directly on their integral matrices.

Root the hexagon branch at a leaf occupied s-edge in the finite subtree spanned by all occupied s-edges in the dual tree. Its exterior contains no additional selections, and contributes exactly one outside neighbor per selected root endpoint. As in modular-hexagons.cjs, use the two endpoint bits and the two exterior t-neighbor bits to minimize the interior count. At a selected endpoint forbid all three neighbors being selected. During reconstruction also require that any nonempty descendant below an unoccupied shared edge connects across it: its interior t-neighbor and the corresponding exterior t-neighbor must both be selected at one of the two endpoints. Otherwise that cut cannot transmit a path at distance two. Enumerate every admissible split with the specified exact selected and covered counts. A branch of size zero is uniquely empty. A positive-size branch at an empty root edge must select a child endpoint, so the recursion terminates even when a split temporarily preserves its full size. In the integral matrices the child faces use the opposite t orientation to their parent. Repeated shapes are identified by left translation and the marked automorphism T↔T⁻¹. Either direction and either end of the leaf root is represented. This removes duplicates without excluding a possible configuration.

| q | Rooted candidates | Classes | Three-step exposed classes | Largest entry in N | Largest absolute trace in NY⁻¹ | Largest processed left image entry |
|---:|---:|---:|---:|---:|---:|---:|
| 13 | 80 | 8 | 4 | 8 | 10 | 50 |
| 14 | 608 | 56 | 14 | 13 | 15 | 128 |
| 15 | 2,576 | 230 | 78 | 21 | 20 | 338 |
| 16 | 12,580 | 1,078 | 288 | 31 | 27 | 648 |

On one of these shapes, suppose even after adding the left moves its neighborhood remains smaller than 2q. Each of g⁻¹sgY and g⁻¹tgY must then intersect N because each has q points and |N|≥q. Hence the corresponding conjugate equals, in Q, the reduction of an integral u=zy⁻¹ for z∈N,y∈Y. The rotation candidate must have trace 0 mod n; the translation candidate must have trace ±2 mod n and be projectively nonidentity. The trace range in the table makes these exact integral trace tests for every n≥1025.

For each candidate u compute how many points of uY lie outside N. Stop when |N∪uY|≥2q. The q left images are distinct modulo n because Y is injectively marked and left multiplication is bijective. To determine membership in N, entry sums of tested left images and elements of N are at most 648+31=679<n. Thus a projective congruence in this test is exact equality up to sign in Γ. The measured bound applies through the point where a candidate is already ruled out, so no later images are needed. **None of the 384 exposed classes across the four sizes admits both a surviving rotation candidate and a surviving forward-translation candidate.** No assumption about the anchor, its stabilizer, or the arithmetic of n is used. Thus the actual bilateral neighborhood has at least 2q points and contributes at least 4q signed points in terminal and preceding ranks. This completes the theorem.

Run `node verify-terminal-through-32.cjs` from this directory. It checks the exact censuses, finite component bounds, cusp length cutoff and all 1,023 archived level rows.
