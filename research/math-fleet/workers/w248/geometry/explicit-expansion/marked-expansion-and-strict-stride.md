# Every sufficiently separated subsequence is genuinely unimodal, with explicit separation 239

Let a be the first median of the true signed distance in SL₂(Z/n), with N elements. At every principal modulus n≥2,

* g_j>g_i whenever i<j≤a and j−i≥239;
* g_i>g_j whenever a≤i<j≤D and j−i≥239.

Thus every subsequence of occupied radii with successive gaps at least 239 is unimodal, with strict comparisons on its individual sides of the median. Every mode is within 238 of the median, and g_a≥N/117. Any counterexample to the unrestricted adjacent assertion has a contiguous witness of at most 477 ranks. The comparison is about the original coefficients themselves. It gives an explicit uniform constant and strict comparisons beyond the existing qualitative weak-stride theorem.

## From the congruence surface to the marked projective graph

On the finite-area principal modular surface X(n)=Γ(n)∖ℍ the bottom of the nonconstant spectrum satisfies λ₁≥975/4096 (Kim–Sarnak). The quotient for n≥2 is smooth: the possible elliptics of PSL₂(ℤ) are conjugate to powers of the two free-product torsion generators, neither of which is in the principal projective kernel. Normalize area to one, which preserves the Cheeger constant h and λ₁. Since the curvature is −1, the implicit Cheeger–Buser inequality of De Ponti–Mondino at t=2 yields

    h ≥ √(π/2) (1−exp(−2λ₁))/arcosh(exp(2)) > 7/40.

For the numerical lower bound, √(π/2)>5/4, arcosh(e²)<2+log 2<27/10, and exp(975/2048)>500/311 by its fourth-order Taylor lower bound. Thus 1−exp(−2λ₁)>189/500. The cited theorem applies to complete normalized finite-measure spaces; compactness of the cusped surface is unnecessary.

[Sarnak, Fields Institute Lectures, equation (25)](https://web.math.princeton.edu/sarnak/SarnakFieldsNotes.pdf) · [De Ponti and Mondino, Sharp Cheeger–Buser type inequalities, Theorem 1.1 and equation (8)](https://cvgmt.sns.it/media/doc/paper/4217/Buser%40inequalityFinal.pdf)

The projective marked group Q=SL₂(Z/n)/{±I} labels the standard fundamental tiles. Truncate each tile at its own cusp height Y=32. Its area is π/3−1/Y and its new top edge has length 1/Y. The two original vertical sides have length log(2Y/√3); the curved s side has length log 3. The latter follows by integrating dθ/sin θ from π/3 to 2π/3. Adjacent vertical tiles use the same cusp height; the entire s side remains at this cutoff. Thus every tile can contribute at most 2 log(2Y/√3)+log 3=2log(2Y) along its three marked sides.

For any vertex subset C of Q put M=min(|C|,|Q∖C|). Form the union of the truncated tiles on the smaller side. Its area is M(π/3−1/Y), no more than half the total. The surface Cheeger inequality bounds its perimeter below by h times this area. The M cusp tops contribute at most M/Y; all other exposed edges are between C and its complement. Counting these remaining lengths on their endpoint tiles **outside C** bounds them by 2log(2Y)|∂⁺C| even when C is the larger side. Piecewise smooth tile unions have the indicated perimeter bound, or can be approximated by rounded corners. Thus

    |∂⁺C| ≥ [(7/40)(π/3−1/32)−1/32] M/(12log 2) > M/57.

The last strict inequality uses π>157/50 and log2<347/500. The positive Taylor series certifies the logarithm upper bound. Here ∂⁺C is the exterior vertex boundary for precisely s,t,t⁻¹, including possible coincident edges at small levels.

## A signed expansion constant of 1/58

At n>2, for A⊂G=SL₂(Z/n) with |A|≤N/2 let F be the projective fibers with both signs in A, P the fibers with at least one sign, and S the number of singleton fibers. The closed signed neighborhood fills both signs of every fiber in the closed projective neighborhood of F and meets at least one lift over every fiber in the closed neighborhood of P. Its new-vertex count is consequently at least |∂⁺F|+|∂⁺P|. Since |A|=2|F|+S≤|Q|, both |P| and |Q∖P| are at least |F|, and |F|≤|Q|/2. Thus this gives at least 2|F|/57=(|A|−S)/57 new vertices.

Independently, within every cyclic square of the rotation S the number of exterior rotation neighbors is at least the number of antipodal pairs occupied on exactly one sign. For occupancy 1,2 adjacent,2 opposite,3 these numbers of boundary vertices are respectively 2,2,2,1 and the singleton-pair counts are 1,2,0,1. Empty and full squares contribute zero. Hence the signed boundary has size at least S. Combining the two estimates gives |∂⁺A|≥|A|/58. At n=2 the group already equals its projective version. The signed closed neighborhood grows by a factor at least λ=59/58 until half-volume.

## Consequences for the actual adjacent problem

Write B_i=Σ_(d≤i)g_d and T_i=Σ_(d≥i)g_d. If i<j≤a, expansion successively from B_i to B_(j−1), then at B_(j−1), gives g_j≥λ^(j−i−1)g_i/58. If a≤i<j then T_(i+1)≤N/2; the closed neighborhood of T_(u+1) is contained in T_u. Expansion backwards from T_j to T_(i+1) gives g_i≥λ^(j−i−1)g_j/58. As 59^238>58^239, a gap of 239 forces the stated strict comparisons. Only one pair in a fixed spaced subsequence can cross the median, proving unimodality. Applying both expansions immediately next to the median gives B_(a−1)≤58g_a and T_(a+1)≤58g_a, so N≤117g_a.

A nonunimodal finite sequence has a constant interval [u,v] immediately preceded by a strictly larger rank and immediately followed by a strictly larger rank. If the interval contains a, each of the distances from u−1 to a and from a to v+1 is ≤238. Thus those endpoints and intervening plateau occupy at most 477 ranks. If v<a or u>a, comparison on that side bounds the total witness by 240 ranks. This makes the all-level question equivalent to forbidding a finite-width local sign pattern, though that pattern is still to be excluded over unbounded moduli.

For an additional comparison in the unresolved middle range, let I be the number of strict rises by the time of the first median. One always has g_a≤6φ^I. Through the first loss the integral ranks satisfy s_d≤6φ^d and rise strictly. Subsequently every strict growth factor is <φ by 18270e21f1c8baa5a8c30d48ea32e0ad1e7459f9 for targets d≥4; nonrises contribute at most one. When the first loss occurs at d≤3, the first three steps satisfy the same bound by the small matrix census (for n≥3 they rise strictly through d=3). Thus I≥log_φ(N/702). In particular at least (3/logφ−5.3374−o(1))log n original strict rises occur after the proved 5.3374log n growing prefix and by the first median, uniformly over all n. This counts rises without claiming they form a contiguous block.

The finite comparison in the attached checker uses all exact signed profiles from n=2 through 1024. In this range a gap of three already gives strict ordering about the first median, and gap two fails at 137 distinct levels (for instance n=20, median 12, g₁₂=851<910=g₁₄). The much larger constant 239 above is unconditional over all moduli.
