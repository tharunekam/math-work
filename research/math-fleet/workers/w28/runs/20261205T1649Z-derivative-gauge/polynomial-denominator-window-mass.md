# Short signed windows already receive substantial mass from polynomially bounded denominators

For every compact K⊂(0,1) and every fixed t>40/59 there are B,C,c>0 such that the following holds. Put H=1/h and P=H^t, let D_P=∏_{p≤P}p^{B_p} with independent Pr(B_p=1)=1/p, and R_P=φ(D_P)/D_P. Uniformly for x∈K and either sign,

    Pr(0<±(R_P−x)<h, D_P≤H^B) ≥ c h/(log H)^C.

The ordinary law also receives this much mass from the specified finite-prime patterns, allowing an additional independent tail. For the prefix assertion, if t≥1 one can use the construction for any fixed 40/59<t'<1 and require the extra primes up to H^t to be absent. Their absence probability has a positive limit. In particular every signed interval has a polynomial-size list of finite integer configurations carrying the displayed absolute mass. At a hypothetical finite positive derivative the corresponding conditional fraction is at least a negative power of log H; the remaining conditional mass can require much larger lists. No finite positive derivative is established or excluded.

## Stopping the construction early

It suffices to consider 40/59<t<1. Fix 40/59<u<v<t. Choose 17/30<a<b<1 so close to one that (2−a)u<v. Put θ=21/40, the exponent in the Baker–Harman–Pintz uniform lower bound for primes in short intervals. The inequality u>1/(2−θ) ensures 2−1/u>θ. Choose β>0 so large that ∫_a^b(2−z)^β dz>1.

For a signed interval of length h take its midpoint y. Use an enlarged compact interval when necessary. Start with a finite seed ratio r>y and q=r/(r−y) exceeding every chosen prime and a fixed large constant. The seed can be chosen from a finite set uniformly in y by the successive-large-prime construction in [every-window-lower-bound.md](every-window-lower-bound.md). Its initial gap g=r−y could be arbitrarily small for a point near an attained seed. To ensure a *uniform upper bound* on the initial q, use compactness: for each fixed y0 choose one seed with strict r>y0 and q greater than the largest selected prime and the threshold. These inequalities persist in a neighborhood of y0 where q also remains bounded above. A finite subcover gives all the uniform bounds. Enlarge the initial prime threshold to absorb all absolute errors below.

At every node with q<H^u use every prime p∈[q+4q^a,q+q^b]. The child has g'=g(p−q)/p>0 and q'=q(p−1)/(p−q)>p. With constants uniform in the seed and node,

    c q^(2−b) ≤ q' ≤ C q^(2−a).

In particular q'≥q^(1+ε) for a fixed ε>0. Stop at the first q≥H^u. Every stopped q lies in [H^u,H^v] once H is large. The sum of the logarithms of all the primes on a path is O(log H), by geometric growth of log q and p≤2q. The uniform finite seed does not affect this. Every completed denominator is thus ≤H^B for some fixed B.

## The last prime

At a stopped node choose every prime p that puts g' in [h/16,h/8]. The candidate interval is at height ≍q with length ≍h q², since q≤H^v=o(H) and r is bounded below. It lies above q, below 2q<P and above every previously selected prime. Its length is ≥q^(21/40+ε') for some fixed ε'>0 by q≥H^u. The quantitative Baker–Harman–Pintz lower estimate on intervals [z,z+z^(21/40)] gives ≫ h q²/log q primes by tiling, uniformly for large H (one may shrink the containing interval before tiling). Thus the sum of their odds 1/(p−1) is ≫ hq/log q ≫ h/(g log H). Their final ratios are strictly inside the desired signed window, at distance ≫h from its endpoints.

## Odds mass preserved by branching

Write ℓ=log(1/g) and let W be the sum of odds products over all terminal continuations of a node. The short-interval PNT and partial summation from the linked interval proof give, for all sufficiently large q,

    Σ_p (p−1)⁻¹ (g/g') (log(1/g')/ℓ)^β ≥ 1.

Indeed its limit is ∫_a^b(2−z)^β dz. This input uses the short-interval PNT only in the broad steering range a>17/30. At a stopped parent ℓ≤log H+O(1), so its last-prime bound gives W≥c(h/g)ℓ^β/(log H)^(β+1). Backward induction with the preceding inequality gives the same bound at the seed. Every leaf specifies a distinct sorted prime history and no leaf extends another. Enforcing exactly the selected pattern through P supplies the common factor ∏_{p≤P}(1−1/p)≫1/log H. The finite seed odds are bounded below and the resulting total is ≫h/(log H)^(β+2). This proves the assertion with C=β+2. For the ordinary law one may additionally suppress all primes between P and H² if P<H², at a fixed positive asymptotic cost, then use Markov's inequality for the O(H⁻²) mean remaining loss. The chosen interior margin absorbs this loss.

The prime inputs are Baker–Harman–Pintz, [The difference between consecutive primes, II, final lower bound](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31), and Guth–Maynard, [New large value estimates for Dirichlet polynomials, Corollary 1.3](https://doi.org/10.4007/annals.2026.203.2.6). This is a paper proof.
