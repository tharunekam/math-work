# A bounded-cubic counterexample forces logarithmic multiplicity of noncanonical three-pair patterns

Let A⊂ℕ be an ordinary B₃ set whose count up to x is at least αx^(1/3) at every sufficiently large x, for some α>0. This is the positive-liminf obstruction in the original problem. Given integers H,s≥1 and 0<u<v<H, let ν(u,v) be the largest number of translations

    t, t+su, t+sv in 2A,     Hs < t < t+sv ≤ H²,

with all six sites in the three unordered pair representations distinct and with the sites of different chosen translations mutually disjoint. Repeated summands are permitted in the definition of B₃, while our counted pair representations use different sites.

For H sufficiently large and H/s sufficiently large in terms of the lower count constant and its threshold,

    Σ(0<u<v<H) ν(u,v) ≥ c_α H² log(H/s).                      (1)

In particular some pattern has at least c'_α log(H/s) completely site-disjoint occurrences. At least c''_α H^(4/3) log(H/s) patterns have this order of multiplicity (with a smaller positive constant). The estimates are uniform in the prescribed stride, for example for every s≤H^(1−ε) at once. For each counted pattern all three nonzero pairwise distances of {0,su,sv} are outside A−A. The occurrence set also has no nonzero difference in A−A. For each selected matching with origin set T the entire sum T+{0,su,sv}+A is direct: the three coordinates are jointly determined by their sum. These are genuine noncanonical additive rectangles in the pair sumset. Each individual six-site record can be required to lie in one physical site shell (X,LX] of fixed ratio L. Any chosen positive proportion of the eligible shells still contributes the corresponding proportion of the logarithmic bound.

Conversely, if a B₃ row has a sequence H→∞ and s with H/s→∞ on which the left side in (1) is o(H² log(H/s)), its original normalized count has liminf zero. This criterion retains integer incidence across scales. The existence of rows with bounded cubic price is still open.

## Independent pair records at each annulus

Let C(x) count A up to x. Cubic local packing gives C(x)≤C x^(1/3) for all large x. Choose a fixed integer L≥2 so large that C(LX)−C(X)≥c₁ X^(1/3) for every sufficiently large X. Use only sites in the physical shell (X,LX]. Their distinct unordered pairs already give at least c₂ X^(2/3) different labels in (2X,2LX]. The identical argument works for any independently chosen subset of at least a fixed positive multiple of X^(1/3) sites in each selected shell.

Partition that pair-label interval by the residue modulo s and the physical half-open intervals of width Hs starting at multiples of Hs. For X≥Hs this gives at most C_L X/H nonempty cells. View the pairs in a cell as edges of a simple graph on A. For a fixed site, possible partners belong to one interval and one congruence class with at most H consecutive positions after translating and dividing by s. Those partners still form an ordinary B₃ set on that integer interval. If there are d partners, binom(d+2,3)≤3H, so every vertex degree is at most D₀=C₂ H^(1/3) with an absolute C₂.

Discard cells with fewer than 8D₀ pair edges. They contain altogether at most C₃ X/H^(2/3) pair labels. Choose c₀>0 depending only on the count constants, with c₀≤1/(2L), small enough that this is at most c₂ X^(2/3)/2 whenever X≤c₀ H². In each retained cell of size m, there are at least m(m−2D₀)(m−4D₀)/6 ≥ m³/24 unordered choices of three pairwise site-disjoint edges. Sorting their sums gives exactly one translation and ordered offset pair u,v as above. The sum of m³ over the retained cells is at least their total mass cubed divided by the square of their number, hence at least c₄ H². This is the critical exponent: the contribution per annulus is bounded below independently of X.

Use disjoint annuli starting at X=Hs,LHs,L²Hs,… up to c₀H². For H/s large there are at least c₅ log(H/s) such annuli. Their labels fit the stated physical range and different shells use disjoint sets of sites. The proof contributes c₄H² separately for each retained shell, even if the choice of retained shells varies with H and s. This gives the asserted total before demanding disjointness between translations.

## Matchings, absence of site gaps, and scarcity of individual patterns

At fixed (u,v), a site z and its choice of one of the three pair labels determine at most one proper occurrence. Write its pair as z+b. Another designated pair c+d has fixed difference e from z+b. Thus c+d−b=z+e with b distinct from c,d. Two such representations would give a three-sum equality after moving the two negative sites across. Equality of multisets forces the negative sites to agree and the two unordered positive sites to agree, since no negative site occurs in its own positive pair. The last pair is now fixed by its sum and the B₂ property. Thus at most three proper records contain a particular site. Greedily choosing a record eliminates at most 1+6(3−1)=13 records including itself. This gives (1) for the matching number.

If two different pair sums differ by e−f for two sites e≠f in A, their B₃ equality after adding one site implies the pairs are f+z and e+z for a common z. This excludes every internal site gap from a proper pattern. If two origins differ by such a site gap, apply the same observation to each position of the pattern across the origins. Each pair in the first occurrence must then contain the same site f, contradicting its internal disjointness. This is the direct alternative in [the classification of repeated pair patterns](RecurrentPairPatternClassification.md). Here it is forced in large multiplicity by the positive lower count. All 3|T| pair labels in the chosen rectangle have disjoint underlying site pairs and are distinct. By the same shared-site identity no two of these labels can differ by a nonzero site gap. Hence adding A to the whole rectangle is one-to-one, proving the three-factor direct-sum assertion.

Finally ν(u,v)≤C(H²)/6=O(H^(2/3)), since its chosen records are site-disjoint. Patterns below half the average lower bound in (1) account for at most half its total. Dividing the remainder by this per-pattern cap gives the stated bound on the number of distinct rich patterns.
