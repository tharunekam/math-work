# Exceptional prime intervals and the two largest selected primes

Gafni and Tao identify a gap in the proof of the sub-half-power estimates in Bazzanella's Lemma 1. Those estimates had supplied the prime input for the previous five rectangles and continuous wedge. The exact region from continuous-pair-kernel.md is therefore withdrawn pending a separate justification. The region below follows instead from Gafni and Tao's Theorem 1.3; it has conditional mass between 0.007205497912247 and 0.007205497912248. Its integrated entropy contribution gives a slightly stronger necessary condition. [Gafni and Tao, Lemma 1.1 and Section 3](https://arxiv.org/html/2505.24017v1#S3).

## The certified region

Assume a finite positive ordinary derivative at an interior point, and use the signed conditioning windows and largest two selected exponents v>u of mixed-prime-ladder.md. Put α=30/43. Take θ=0.14,0.16,…,0.44. For each such θ let m be the corresponding certified upper bound on the exceptional-set exponent in arithmetic/gafni-tao-pair-kernel.json. For

    1/(2−θ) < v < 1/(2−θ−0.02),
    max(αv, (1−v(1−m))/2) < u < 1/2,

the joint law has exact limiting density dv du/v. At the last θ extend the upper endpoint of the v interval to α. All statements on these open regions mean convergence against compactly supported continuous test functions. The density also admits the lower continuation test from mixed-prime-ladder.md.

Gafni and Tao define the exceptional sets using lengths z^θ. The averaging proof of sub-square-root-pair-kernel.md applies to these variable lengths as follows. For a dyadic V and a terminal inverse interval J of length ≍T=V²/H, integrate (ψ(z+z^θ)−ψ(z))/z^θ over z∈J. A prime power n farther than O(V^θ) from the ends of J is counted with relative weight 1+O(V^(θ−1)): the integral of dz/z^θ from the solution of z+z^θ=n to n has that value by the mean value theorem. Only two endpoint strips of total length O(V^θ) remain. Thus the absolute discrepancy from ψ(J) is O(V^θ log V + V^(θ−1)T log V). After summing over possible preceding primes the loss is negligible, because V^θ/T tends to zero with a power margin. On the exceptional starts use the trivial O(log V) bound on the averaged integrand. The disjointness of terminal windows at u<1/2 bounds their total exceptional loss by O(V^(m+ε) log V). Strong subtraction against U²T/(V log U), with U=H^u, is exactly 2u>1−v(1−m). Higher prime powers are negligible since every m>1/2. The remaining preceding-prime integral has its uniform prime number theorem because u>αv. These estimates supply the full absolute two-prime kernel as in the earlier proof; no density hypothesis enters. [Gafni–Tao, Definition 1.1 and Theorem 1.3](https://arxiv.org/html/2505.24017v1#S1.SS2).

## Bounding the exceptional exponents

For each fixed θ the theorem permits the maximum of 1−θ and the supremum, for 1/2<σ<1 with (1−θ)A(σ)≥1−10⁻⁶, of the smaller of

    (1−θ)(1−σ)A(σ)+2σ−1,
    (1−θ)(1−σ)A*(σ)+4σ−3.

The slack is permitted by taking ε=10⁻⁶/(1−θ) in the infimum. Use the published bounds for A in Table 1, holding 5/4 fixed between 14/15 and 23/24 and using 1 above 23/24. Those last two bounds follow directly from monotonicity of the table's decreasing upper estimates. For σ>3/4, Section 3 also records Heath-Brown's A*≤12/(4σ−1); at σ=3/4 the adjacent estimate gives 6 as well. Below 3/4 the second bound is unnecessary. [Gafni–Tao, Table 1 and Section 3](https://arxiv.org/html/2505.24017v1#S3).

The exact-arithmetic check covers σ by cells [i/12000,(i+1)/12000]. The Table 1 upper bound increases up to 7/10 and decreases thereafter, allowing downward jumps. Its appropriate endpoint is a cell-wide upper bound. A cell is excluded only when its entire density range fails the slack inequality. In a retained cell use the left endpoint for 1−σ and the right endpoint for each positive additive term 2σ or 4σ. Round both resulting upper bounds upward to millionths before taking their minimum. Taking the maximum over all cells gives each listed m. This verifies bounds on whole intervals rather than sampling values of σ.

## Entropy and arithmetic receipt

Integrate over these panels using the disjoint stopped-rank transitions and remaining lower single-prime branch of continuous-pair-kernel.md. The linear lower edges intersect αv at an explicitly rational crossing. On each piece the density is 1/v, so all integrals are rational terms plus a single rational multiple of a logarithm. The checker encloses that logarithm using the prior rational Taylor bounds, and rounds each contribution outward before summing. It returns

    0.329977319795919 ≤ certified entropy constant ≤ 0.329977319795920.

Thus the conditional entropy liminf divided by log H is at least 0.329977319795919. At a nonattained rational centre the conditional mean of log of the reduced denominator, divided by log H, has liminf at least 1.329977319795919. These conclusions use the individual replacement panels, independently of the withdrawn wedge geometry. The arithmetic receipt is reproducible with `node arithmetic/gafni-tao-pair-kernel.js` from this run directory. It is a check of constants in an analytic necessary condition. The original Erdős 50 question remains open.
