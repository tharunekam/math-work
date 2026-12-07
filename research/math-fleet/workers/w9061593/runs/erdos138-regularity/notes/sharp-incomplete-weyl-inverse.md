# Explicit inverse estimates for large incomplete quadratic and cubic sums

These estimates supply the N^−2 or N^−3 accuracy needed at a dimension step of Schmidt's simultaneous recurrence argument. The small-shift inverse producing only O(1/N) error is not sufficient for this purpose. All results hold uniformly over lower-order polynomial coefficients.

Let e(t)=exp(2πit) and ‖t‖ the distance to an integer. If |Σ_{n=1}^N e(θ n²+bn+c)|≥δN, set s_N=1+log(2N), X=ceil(128 δ^−2 s_N). For 0<δ≤1 and N≥256 δ^−2 s_N there is 1≤u≤32δ^−2 such that ‖uθ‖≤2X/N².

Indeed with β=2θ, squaring and summing over actual length-N−h overlaps bounds |S|² by N+2Σ_{h=1}^{N−1} min(N,1/(2‖βh‖)), with the fraction interpreted as infinite at zero distance. Apply ordinary Dirichlet approximation with denominator cutoff floor(N²/X) and reduce to lowest terms a/q. Then q≤N²/X, |β−a/q|≤1/q², and ‖qβ‖≤2X/N². If q≥2, group h into consecutive blocks of floor(q/2) members. The points βh in each block have mutual distance at least 1/(2q), since a/q has exact denominator q and the perturbation on each nonzero difference of these indices is at most 1/(2q). The kth smallest distance to an integer is at least (k−1)/(4q); the sum on one block is at most N+2q(1+log q). There are at most 4N/q+1 blocks. Hence

  δ² ≤ 8/q + (3+16(1+log q))/N + 4q(1+log q)/N².

Because q≤N² and q≤N²/X, the last two terms together are <δ²/2 under the displayed assumptions. Thus q≤16δ^−2, also true at q=1, and u=2q gives the claim. The weak N≥ condition leaves N²/X≥2.

For a cubic with leading θ put B=2^12/δ. If N≥B^100 s_N² and |Σ_{n=1}^N e(θn³+bn²+cn+d)|≥δN, there is 1≤u≤B^11 such that ‖uθ‖≤B^21 s_N/N³. Squaring the original sum first shows at least δ²N/4 shifts h with derivative sum of norm ≥δ²N/8: the diagonal contributes N, the small overlaps at most δ²N²/4, and each large one at most 2N. Each such derivative has quadratic leading coefficient 3hθ and interval length M=N−h≥δ²N/8. Apply the quadratic estimate with relative threshold δ²/8. Its assumptions hold at M, and it produces q_h≤B⁴ with ‖3q_h hθ‖≤B⁸ s_N/N². Pigeonholing these bounded positive integers gives a single q≤B⁴ and at least σN distinct h for which this holds, with σ=B^−6.

Here is the extra power of N. In the good set choose a positive gap t≤2/σ between adjacent indices. Put β=3qθ and ε=B⁸s_N/N², so ‖tβ‖≤2ε. A residue class modulo t contains at least σN/t hits. Its extreme hits have difference kt with k≥σN/(2t), using N≥2t/σ. The original hit condition gives ‖ktβ‖≤2ε. The short-gap residual has no further wrap since k‖tβ‖≤2Nε<1/2. Consequently ‖tβ‖≤2ε/k≤4ε t/(σ N). With u=3qt this yields both stated bounds. This argument needs the true N^−2-scale approximation for the large quadratic derivatives and a positive density of shifts sharing their denominator.

The integer replay checks 324 rational rotation experiments in which the long separation strictly improves the initial short-gap error allowance, with improvement factors up to 255. It also verifies 57,000 actual cubic derivative coefficients on incomplete intervals and the exact-overlap identity up to rounding of the final trigonometric sum. The Lean source isolates the integer no-wrap amplification and the polynomial derivative identities. These are research components of the independent dimension-efficient proof, detached from any theorem or PR completion claim.
