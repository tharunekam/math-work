# Exact contribution of the primes above the positive-label time cutoff

Fix x in (0,1) with bounded upper symmetric Euler-ratio density. For squarefree C with φ(C)/C>x put t=T_C=1/(φ(C)/C−x), H_C=log C/log t and V_j(C)=t H_C^j/(C log²t). As elsewhere on W28, impose t>T₀ with T₀ fixed and sufficiently large. Let S_j(X) count V_j over t≤X, P⁺(C)≤t. Let S_(j,A)(X) enlarge the last condition to P⁺(m)≤T_m^A for fixed real A≥1. This normalization addresses the original unsmoothed terminal horizon. In particular the drift of the first moment contributes to the signed weight U=V₁+V₀/4.

If S₀(X) diverges, then S_(0,A)=A S₀+o(S₀). If S₁(X) diverges, then

    S_(1,A)=A S₁+A(A−1)S₀+o(S₁).

In the latter case S_(U,A)=A S_U+A(A−1)S₀+o(S_U), including when S₀ stays bounded. Bounded S₀ gives bounded S_(0,A) by the companion core comparison. The ratio H_C is bounded below on large positive labels by the cylinder estimate t≪_x C log(2C).

There is also a marked law. From each terminal m strip its largest prime while that prime exceeds the current T, and let C be the first eligible ancestor. For a continuous w:[1,A+1]→[0,1] mark every removed prime p by w(log p/log T_C), with any bounded [0,1]-valued extension above A+1. For any bounded parent statistic |F(C)|≤1, if S₀ diverges then

    Σ_m V₀(m) F(C) ∏_{p removed} w(log p/log T_C)
      = exp(∫₁ᴬ w(z) dz/z) Σ_C V₀(C)F(C) + o(S₀(X)).

The same statement holds for finitely discontinuous piecewise continuous w. Parents range over the original eligible set through X. Terminals whose stopping core meets the fixed lower threshold only after truncation have bounded total weight, as justified below. Thus, after normalization by S_(0,A), the deleted log-prime locations have the generating functional exp(∫₁ᴬ (w(z)−1)dz/z) of the Poisson process on [1,A] of intensity dz/z. The estimate is uniform in bounded parent statistics for each fixed w. Setting w=e^(−sz) for fixed s≥0 and taking F(C)=e^(−sH_C) also gives the corresponding Laplace factor for terminal heights. This last claim follows since on the finite good paths below the factor log t/log T_m tends uniformly to 1; for any nonnegative h, the difference between exp(−sh) and exp(−sch) tends uniformly to zero as c→1.

## Deleting all large primes

Strip each terminal until its first eligible C, including a core at or below T₀. This always terminates at the latest at C=1. Every positive time is at least 1/(1−x)>1. If p is deleted while p>T at the child, its parent's time (p−1)T/(p+xT) lies between T/4 and T. Its child's V₀ divided by its parent's V₀ is at most 4/p. Hence a path of length k has all distinct removed primes in (t,(4^k t)^A]. The sum of reciprocals over this interval is at most M_k=O_(x,A)(1+log(k+2)), uniformly even at small t, by Mertens' theorem. Their sorted k-element subsets have sum of reciprocal products ≤M_k^k/k!. Exactly H_m≤H_C+kA, since each removed p≤T_m^A. Therefore paths of length k>K cost at most

    O_(x,A,j)(1+S_j(X)+S₀(X)) · Σ_{k>K}(1+k)^j (4M_k)^k/k!.

The series converges and its tail tends to zero. Any fixed eligible core below T₀ incurs bounded total cost even across the entire horizon, and there are only finitely many such cores because their primes are bounded. Each core and its sorted reinsertion set occur at most once. This establishes the uniform fixed-length truncation for j=0,1.

We also need the local bound Σ_{Z<T_C≤2Z} V_j(C) = O_(x,j)((log Z)^(j−1)) for eligible cores and j=0,1. The Euler prefix through 10Z² has atom at C of size ≫1/(C log Z). Condition on the independent Euler loss beyond that cutoff being ≤4/Z, which has positive probability bounded away from zero by its mean. A hit by this prefix is then carried into a fixed O(1/Z) interval about x, of probability O_x(1/Z). Under the prefix law H=log C/log Z has uniformly bounded exponential moment, since Σ_{p≤10Z²}(exp(log p/log Z)−1)/p=O(1) by Mertens' first theorem. Splitting at H=6 log Z bounds E[H^j 1_hit] by O_x((log Z)^j/Z), giving the asserted dyadic bound.

## The finite paths and Mertens' factors

For each fixed k≤K, choose δ>0 small enough that 1+δ<A−δ when A>1. The case A=1 is immediate. On a good path all removed primes exceed t^(1+δ). For a fixed number of insertions their reciprocal sum is O(K t^(−1−δ)). Equivalently 1/T_m=1/t−R_C(1−∏(1−1/p)), hence T_m/t=1+O_K(t^(−δ)). Thus, uniformly on these paths,

    V₀(m)=V₀(C)(1+o(1))/∏p,
    V₁(m)=V₀(C)(H_C+Σ log p/log t)(1+o(1))/∏p.

Every subset of at most K primes from (t^(1+δ),t^(A−δ)] gives a valid child set with exactly C as its stopped core: all primes exceed P⁺(C), the intermediate times are (1+o(1))t, and stripping them in decreasing order is forced. In the other direction the good primes of an allowed terminal are ≤(4^K t)^A≤t^(A+δ) at large t. A path containing a prime in (t,t^(1+δ)] costs O_(x,A,K)(δ+o(1)) times the parent weight, by the bound 4/p at each deletion, the fixed number of placements and Mertens' estimate. The boundary strip [t^(A−δ),t^(A+δ)] has the same vanishing bound. The height factor in these estimates is O_(A,K)(H_C+1). Terms with X/2<t≤X may be dropped from the lower comparison for sufficiently large t. Their eligible V_j sum is O((log X)^(j−1)), negligible against a divergent S_j for j=0,1. The upper comparison keeps t≤X since stripping reduces time. This explains the range of unconditioned moment statements.

For primes p between t and t^A the product of (1+1/p) tends to A. The weighted version with w(log p/log t) tends to exp(∫₁ᴬ w(z)dz/z). This follows by partial summation or finite step approximations in Mertens' formula for Σ1/p, since Σ_{p>t}1/p²=o(1). For the first moment the exact finite expansion gives an extra additive multiplier Σ log p/[(p+1)log t]→A−1, by Mertens' first theorem. The truncated subset sums approach the full products uniformly as K grows, by the elementary symmetric sum factorial bound and its first marked variant. Taking X→∞ first at fixed K,δ, then δ↓0, then K→∞, proves all formulas. Bounded weights or a sign-changing F are handled by absolute error bounds on the omitted sets. [Mertens' first and second theorems](https://math.mit.edu/classes/18.785/2016fa/ProblemSet9.pdf)

## Uniform zeroth-moment amplification

For S₀(X)→∞ the zeroth-moment formula strengthens to

    sup_{A≥1} |S_(0,A)(X)/(A S₀(X))−1| → 0.

Here the power may depend arbitrarily on X. For an eligible core of time t group its descendants by G≤T_m/t<2G, G=2^g. Every removed prime p lies between t and (2Gt)^A. At its deletion the change of time is (1+xT_child/p)/(1−1/p)≤4. The total time ratio is F≥G, so F≤F²/G. Ignoring the logarithmic denominator gain, the normalized V₀-weight in this group is at most G^−1 ∏(1+w_p), with w_p=min(4,(1+2Gt/p)/(1−1/p))²/p. For p>2Gt, w_p−1/p≪Gt/p². Below 2Gt the excess is ≤15/p. Mertens' theorem and t≥1/(1−x)>1 give

    ∏(1+w_p) ≪_x A (1+g)^C

for an absolute exponent C (enlarging the x-dependent constant). Thus g>g₀ costs at most A times a uniform tail tending to zero as g₀ grows. Also, requiring any removed p in (t,t^(1+δ)] costs O_x((δ+o_t(1))A) summed over every g: multiply each product bound by the probability of any such mark under its independent product law, at most 16Σ_{t<p≤t^(1+δ)}1/p. These estimates also give O_x(A) total per each fixed small core.

It remains to count paths with T_m/t≤2G₀, where G₀=2^g₀ is now fixed, and primes all above t^(1+δ). First allow every reciprocal-weighted subset up to (2G₀t)^A. The normalized probability of tΣ_{p|d}1/p>ε is O(t^(−δ)/ε) by Σ_{p>t^(1+δ)}1/p². Removing those paths costs O_(G₀)(A t^(−δ)/ε), because each true weight is at most 2G₀ times the reciprocal weight. On all remaining sets, R_C(1−∏(1−1/p))≤ε/t, so t≤T_m≤t/(1−ε), and all intermediate positive times are in the same interval. For fixed δ the far primes all exceed these times eventually. In particular reinserting a subset in increasing order then deleting in decreasing order recovers exactly the given core C.

The upper comparison is now the ordinary reciprocal product over t<p≤(t/(1−ε))^A, times 1/(1−ε). Uniformly for all real A≥1, the product is A(1+O_ε(1/log t)), by the uniform Mertens error at every upper endpoint greater than t. For the lower bound, for A≥1+δ use subsets from (t^(1+δ),t^A] with tΣ1/p≤ε, and for A<1+δ use the empty subset. The first product is (1+o(1))A/(1+δ) uniformly, and its good sets retain 1−O(t^(−δ)/ε) of its reciprocal weight. Their V₀ weights are at least (1−o(1))V₀(C)/d at large t, since T_m/t≥1 and log T_m/log t≤1+O_ε(1/log t). For every good descendant the terminal horizon is respected if t≤(1−ε)X. The eligible cores in the remaining top band contribute O_x(1/log X) to S₀ for ε≤1/2 by the local bound above. Uniform contributions of bounded cores cost O_x(A), and are negligible against A S₀(X). First choose g₀ to control the summable tail, then choose δ and ε small, and finally let the core-time truncation and X grow. This proves uniformity.

The same truncation gives a uniform first-moment estimate if S₀(X)→∞ (then S₁ also diverges):

    sup_{A≥1} |S_(1,A)−A S₁−A(A−1)S₀|/[A S₁+A² S₀] → 0.

In a growth bin the terminal height is ≤H_C+Σ(log p/log(Gt)). Under the independent growth-bin law with probabilities w_p/(1+w_p), the second moment of this last sum is O_x(A²). Indeed w_p≤16/p, the first moment is O_x(A) by Mertens' first theorem and log(2Gt)/log(Gt)≪_x1. The variance is at most a constant times A² by Σ_{p≤z}(log p)²/p≪(log z)². Thus the high-growth tail costs O(A(H_C+A)) times the same summable tail. In the other bins Cauchy–Schwarz bounds the cost on a discarded event of probability b by O(A(H_C+A)√b), allowing the very same near-prime and excessive-loss deletions. This second-moment estimate also holds for the ordinary reciprocal law on primes between t and (2G₀t)^A with denominator log t, at fixed G₀. All constants used before the limit t→∞ may depend on G₀.

For the good subsets the height differs from H_C+Σ(log p/log t) by a uniform *relative* factor 1+O_ε(1/log t). The finite reciprocal subset product on the whole interval (t,t^A] is A(1+O(1/log t)), and its normalized expected added height is A−1+O(1/log t) uniformly in A by Mertens' first theorem. The lower interval (t^(1+δ),t^A] changes that expected height to A−1−δ+O(1/log t) and the product to A/(1+δ) times 1+O(1/log t). The upper endpoint (t/(1−ε))^A changes the full expected height by O_ε((1+A)/log t) and the product by relative O_ε(1/log t). For 1≤A<1+δ the empty subset suffices for the lower comparison, because the lost first-moment term is O(δ)(H_C+A) in units of A. These estimates bound the total errors relative to A(H_C+A) per eligible core. The final time band costs O_x(A)+O_x(A²/log X) by the two dyadic bounds. The bounded initial cores cost O_x(A+A²); these totals are negligible relative to A S₁+A²S₀ since both sums diverge. This proves the uniform first-moment assertion.

## Integrable functions of the largest-prime height

The fixed-power comparison in the companion all-support paper has the uniform upper bound S_(j,a)≪_(x,j) a^(j+1)(1+S_j+S₀) for a≥1. This permits a limit over all squarefree positive labels, without bounding their largest prime. Distinguish the largest-prime height J_m=max(1,log(max(1,P⁺(m)))/log T_m) from H_m=log m/log T_m. Use P⁺(1)=1. If Ψ:[1,∞)→[0,∞) is finite, nonincreasing and ∫₁^∞ z^j Ψ(z)dz<∞, then through the original terminal horizon,

    Σ_m V₀(m) Ψ(J_m) =
      [Ψ(1)+∫₁^∞ Ψ(z)dz] S₀ + o(S₀)                         (S₀→∞),
    Σ_m V₁(m) Ψ(J_m) =
      [Ψ(1)+∫₁^∞ Ψ(z)dz] S₁ + [∫₁^∞(2z−1)Ψ(z)dz] S₀
      + o(S₁)                                                   (S₁→∞).

For fixed a the cumulative weights are the preceding polynomials a S₀ and a S₁+a(a−1)S₀ up to the indicated errors. The actual atom at J=1 contributes exactly Ψ(1)S_j. On each bounded interval strictly above 1, upper and lower step approximations to the monotone Ψ converge against these continuous polynomial increments. The interval directly above 1 has normalized mass tending to zero as its width tends to zero, also if Ψ jumps at 1. The apparent dependence of the first-moment normalized polynomial on S₀/S₁ causes no problem since that ratio is bounded. Finally, the dyadic tail after R costs O((1+S_j+S₀) Σ_{2^k≥R} 2^{k(j+1)} Ψ(2^k)), tending uniformly to zero relative to the diverging normalization by integrability and monotonicity.

In particular Ψ(z)=z^(−s) gives coefficient s/(s−1) on the original moment for s>j+1. The j=1 formula has the additional coefficient s/[(s−1)(s−2)] on S₀. All large-prime removal and reweighting count genuine squarefree labels. These formulas do not remove the unresolved signed contribution at the true cutoff.

The arithmetic replay independently reconstructs the stripped paths and evaluates the finite marked products and first marked moments. The unknown signed contribution at the true cutoff remains open.
