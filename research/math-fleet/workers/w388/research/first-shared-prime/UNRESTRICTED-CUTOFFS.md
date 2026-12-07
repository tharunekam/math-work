# Short intervals at the two boundary multipliers for true optimizing cutoffs

Write P(z) for the least prime strictly above z. For x in [X,2X] let H=Y(x), M=⌊H/(2x)⌋ and t=H/(2M) whenever M≥1. The previous note obtains very short candidate windows when M is polylogarithmic. The following result has no upper hypothesis on M.

**Prime cutoffs.** Given ε>0, outside Oε(X^(281/300+ε)) prime cutoffs p in [X,2X], both (p,p+C X^(9/20)] and (t,t+C X^(9/20)] contain at least c₀ X^(9/20)/log X primes, whenever M≥1. Here C and c₀ are positive constants independent of X and H (they may depend on ε). At exponent 1/2 the exceptional count improves to Oε(X^(22/25+ε)).

**Real cutoffs.** There is an absolute η>0 such that the same conclusion at exponent 9/20 holds for every real x in [X,2X], with M≥1, outside a set of Lebesgue measure O(X^(1−η)). An analogous bound holds for the number of exceptional integer cutoffs. No conjecture on the order of Y, and no sampling of random optimizing heights, enters either assertion.

These are statements about the availability of prime labels. A particular pair of sites must still have the corresponding divisible difference to realize a shared hit. For the first-prime optimization in `TWO-CANDIDATES.md`, outside the stated exceptional sets and with M≤X^(11/40−ε), the exact threshold Δ is the lesser of the two next-prime queries at M and M+1. Indeed g(t)=P(t)−t≪X^(9/20), and M²g(t)=o(X); this implies the sufficient inequality there, for any fixed flank constant C₁>0. At least a constant times X^(9/20)/log X potential labels from one of these two multipliers are available by D=d+O_{C₁}(M X^(9/20)), with d the prime-free optimum defined in that note.

## Compress the exceptional prime-poor origins

Use Olli Järviniemi, *On large differences between consecutive primes*, Theorem 3.2. For c=9/20 or 1/2, and any ν>0, the number of pairwise disjoint intervals [n,n+n^c], n an integer in a fixed dyadic block near X, containing at most d₀ n^c/log X primes above n, is Oν(X^(b+ν)), where b=9/50 or 7/100, respectively. The threshold d₀ can be chosen positive for each fixed ν. [Primary theorem, pages 10–11](https://arxiv.org/pdf/2212.10965).

The possible arguments z=p,x,t all lie between X and 4X since M≥1 implies x≤t<x+x/M. Let B be the bad integer origins in that range, enlarging dyadic endpoints by a constant if necessary. A maximal pairwise disjoint family of bad intervals has at most O(X^(b+ν)) members. Every omitted bad interval intersects one of that family. Their lengths are all O(X^c). Consequently B is contained in O(X^(b+ν)) intervals of length O(X^c), and |B|≪X^(α+ν), with α=b+c. If ⌊z⌋ is a good origin then (z,z+C X^c] is prime-rich for fixed sufficiently large C: there is no integer strictly between ⌊z⌋ and z, and the short interval from ⌊z⌋ fits on the right. This also transfers the good property when z itself is prime, as the interval is open at its lower endpoint.

## A variable quotient of increasing integer heights

First let x=p range over prime cutoffs. The optimizing integer H(p) is strictly increasing: at a newly adjoined prime one can patch the next uncovered site. Put n=⌊t⌋. If M≥K₀, then p≤n≤p+2X/K₀. Thus n∈B forces p into one of O(X^(b+ν)) intervals, each of length O(X^c+X/K₀+1). This part costs
```
O(X^(α+ν) + X^(1+b+ν)/K₀).
```

For 1≤M<K₀ split into O(log X) dyadic ranges K≤M<2K. Partition [X,2X] into cells of length X/K (the last may be shorter). In a nonempty cell take the first and last participating cutoffs, and write ΔH for the difference of their heights. There are O(1+ΔH/X) different integers M possible in the cell. To see this, for any two participating cutoffs use H≤8XK and the cell length X/K to bound the denominator-change contribution to H/(2p) by an absolute constant. The numerator-change contribution is at most ΔH/(2X). The monotonicity of H and the fact that all participating heights lie between 2XK and 8XK give Σ_cells ΔH≤8XK. Hence the sum of the numbers of possible levels in the occupied cells is O(K).

Fix J≥1. Cells with more than J levels cover O(X/J) integer cutoffs. Each remaining cell allows at most J different levels. For fixed n and M=m, the possible distinct heights are the integers 2mn through 2m(n+1)−1, at most 4K of them. As H(p) is injective, there are at most 4K prime cutoffs per such (m,n). The integer n is in the cell enlarged to the right by at most 2X/K. These enlarged cells have bounded overlap. The total contribution of the other cells is therefore O(JK X^(α+ν)). We used the length of a cell to bound the number of integer cutoffs, which is valid since the chosen K₀ is smaller than X by a fixed power.

Choose
```
K₀ = X^((1+2b−α)/3),      J = (X/(K₀ X^α))^(1/2).
```
Adding the dyadic estimates gives an exceptional exponent (2+2α−c)/3 plus arbitrarily small ε. The numbers are 281/300 for c=9/20 and 22/25 for c=1/2. The original cutoff p itself belongs to B on at most O(X^(α+ν)) occasions. The argument covers arbitrarily large M in one step and uses no bound on the growth of H.

## From primes to integer and real cutoffs

Pick a fixed τ=2/15+Δ with sufficiently small Δ>0 and τ<19/100. Apart from prime gaps longer than a constant times X^τ, each optimizing height H(x) occurs on a real interval of length O(X^τ), containing O(X^τ) integer cutoffs. This follows because H is constant between primes and its successive prime values are distinct. For x in the remaining short gaps the previous argument applies using measure, or using the counting measure on the integers. It costs the extra factor O(X^τ) only in the count for a specified (m,n). Cells with many levels and all large multipliers are handled by interval lengths just as before. Choose
```
K₀ = X^((1+2b−α−τ)/3),     J = (X/(K₀ X^(α+τ)))^(1/2).
```
The resulting exceptional exponent for c=9/20 is 281/300+τ/3+ε, strictly below 1.

For completeness, the full measure of the discarded long gaps has a power saving. A. Gafni and T. Tao, *On the number of exceptional intervals to the prime number theorem in short intervals*, Section 3, give μ(2/15+Δ)≤1−9Δ/13 for sufficiently small fixed Δ>0. In a prime gap (q,q′) of length greater than 10(4X)^τ whose endpoints are near X, at least half its length consists of origins y for which (y,y+y^τ] lies inside that gap. All prime powers ≥2 contribute only O((log X)^2) to the von Mangoldt sum there: each fixed power exponent ≥2 has spacing ≫√X near X, and τ<1/2. Thus those origins are genuinely exceptional in the sense of Gafni and Tao for large X. Bertrand's postulate places the full gaps meeting [X,2X] within [X/2,4X], so finitely many dyadic estimates apply. Their total length and total number of integer sites are Oε(X^(1−9Δ/13+ε)). This proves the asserted power saving by combining the two exponents. [Gafni–Tao, Definition 1.1 and the end of Section 3](https://arxiv.org/pdf/2505.24017).

The finite injectivity statements in `PrimeCutoffFibers.lean` are useful in the level count. The short-interval transfer and its cited analytic estimates are written mathematical deductions. The asymptotic order requested in Erdős 687(i) remains open here.
