# A one-sided totient derivative forces mass on the other side

Let F be the limiting CDF of φ(n)/n. Suppose only that the right derivative F′₊(x)=d exists and is finite at an interior x. Write α=30/43. Then

    liminf_{h↓0} [F(x)−F(x−h)]/h ≥ (1−α)d = (13/43)d.

More generally, after removing outcomes with no prime mark in a suitable fixed band, the remaining mass in *every* signed window has a first-order limit determined solely by d. In particular, the estimates can hold when the excluded part on the left has unbounded density. The orientation comes from the fact that marking any prime decreases the totient ratio. This paper result leaves open whether the full ordinary derivative can be finite and positive.

## Absolute occupied-band formula

Put Y=−log X with X=∏(1−1/p)^{B_p}, y=−log x, μ=Law(Y) and h=1/H. The left derivative of the CDF of Y at y exists with L=xd. For fixed α<a<b<1 let N count the marked primes H^a≤p≤H^b. For any fixed bounded interval I, of any sign and of positive length, we have

    Pr(Y∈y+hI, N≥1)/h → L |I| (1−a/b).                            (1)

Here one only differentiates the log-law CDF at ordinates on the left of y.

Fix an integer k≥1. Expand the kth falling factorial of N. The one-prime smoothing and deletion proof in [conditional-poisson-marks.md](conditional-poisson-marks.md) gives

    E[1_{Y∈y+hI} (N)_k]/h → L |I| (log(b/a))^k.                     (2)

We verify the one-sided hypothesis suffices for that application. Distinguish the smallest selected prime of the k-tuple and write U,V for its possible endpoints with H^a≤U≤V≤H^b. The shifts S≥0 from the other distinguished primes obey S=O_k(1/V). For u ≳1/V at the inverse-prime scale, S=O_k(u), and

    μ([y−S−u,y−S])=Lu+o(u)

uniformly, even when S=0. Both endpoints are ≤y, and subtracting the two left expansions proves the assertion, including the uniform O(u) upper bound. Across the shrinking microscopic test window u≫h, so all underlying evaluation points y−S−u+hI are still strictly less than y. End strips from inverse prime cutoffs are bounded using the same left O(u) estimates. The inverse-prime lengths h p² exceed p^(17/30+ε), ensuring the uniform short-interval PNT used in the cited calculation. Repeated prime indices and deleted-bit corrections merely introduce positive integer multiples of the same shifts and an extra O(H^{−a}) odds factor; the same all-left estimate bounds their factorial sums. No bound on μ(y+[0,h]) is used anywhere in (2). This also proves (2) with L=0 by using absolute o(u) on the sampled side.

For every m≥1 the alternating finite sums of (N)_k/k!, from k=1 through 2m or 2m−1, bound the indicator of N≥1 from below or above, respectively. Multiply by the hit indicator, divide by h, use (2), then send m→∞. The exponential series sums to 1−exp(−log(b/a)), giving (1) without needing a zeroth-moment estimate on that side. Taking I=(0,1), then a↓α and b↑1, gives a lower left density for the original ratio law of (1−α)d by the differentiable exponential change of coordinates. More generally every local blowup has at least that multiple of Lebesgue mass on each fixed rescaled interval in the liminf sense. The input on the known right side continues to be d itself.

At d=0 formula (1) says that the occupied-band part is o(h) on both sides. Any large left increment in that case must therefore come from configurations missing the given band at that scale. This does not impose an upper bound on their total weight.
