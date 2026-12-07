# What cutoff amplification does to an existing short successor and its true pair defect

Fix 0<x<1. Let m=Brp be eligible and positive with largest primes r<p, t=T_m→∞. Let n=m/p and assume Q_n=o(t), equivalently p=o(t) on the relevant sequences. This holds for the genuine short terminal offsets 0<p−Q_n≤1 at large p. Write v=p−Q_n, Δ=e_m/e_B and h=log m/log t. For each squarefree amplified descendant md require that repeatedly stripping its largest prime when it exceeds the current positive time ends exactly at m; require P⁺(md)≤T_(md)^A and T_(md)≤X, with A≥1 and X≥t. View r,p as distinguished marks of md even when they are no longer its last primes. Let v_d=p−Q_(nd) and Δ_d=e_(md)/e_(Bd). The weights V_j are the genuine terminal moments.

There are two separate restrictions on using this amplification to remove a bounded-witness short terminal. First, no nontrivial positive extension of m retains r,p as its two last primes once p<Q_m. Second, even after forgetting the ordering and allowing arbitrary cutoff A, the amplified marks above t change the old microscopic offsets by an explicitly small amount.

For j=0,1 put W_0=A V_0(m), W_1=A(h+A)V_0(m). Uniformly in A≥1 and X≥t,

    Σ_d V_j(md) [1−v_d/v + 1−Δ_d/Δ] ≪_x W_j/log t.                  (1)

For fixed δ_0>0 and uniformly for A≥1+δ_0 and X≥t, each of these two summands separately has the exact equivalent with absolute normalized error

    [log t/W_j] Σ_d V_j(md)(1−v_d/v)
                  = log min(1+x,X/t) + o(1),                         (2)

and the same statement holds replacing v by Δ. The o(1) is uniform along any core family with Q_n/t→0; there is no requirement that the logarithmic height h stay bounded. Formula (1) also holds with the bracket replaced by t Σ_(q|d)1/q. In particular the total weights of terminal-scale perturbations above ε are O_x(W_j/[ε log t]). At X≥2t the coefficient in (2) is the strictly positive log(1+x); the logarithmic exceptional scale is sharp. No density assumption is needed for these per-core statements.

## Order and exact displacement

Write R_s=φ(s)/s, L_d=1−R_d. For every positive extension and every b|m,

    T_(bd)=T_b/(1−Q_b L_d),     e_(bd)=d e_b(1−Q_b L_d).

Hence

    v_d/v=(1−Q_m L_d)/(1−Q_n L_d),
    Δ_d/Δ=(1−Q_m L_d)/(1−Q_B L_d).

All ratios lie in (0,1], and their relative loss is bounded by 2Q_m L_d because the loss is at most one and, when Q_m L_d≤1/2, the denominator is ≥1/2. Also L_d≤Σ_(q|d)1/q. For any q|d, R_(md)≤R_m(1−1/q), so positivity forces q>Q_m. In the small-offset regime Q_m≈xt≫p: appending any prime below or at p destroys positivity. The statement remains exact if the extra primes are first formally inserted into B and r,p are subsequently restored.

For the first new prime q>Q_m, the exact time is T_(mq)=tq/(q−Q_m). Thus Q_m<q≤Q_m+t gives an eligible new core, because q is the largest factor and q≤T_(mq). Only q>Q_m+t is stripped on the first reverse step from the stopped core m. In particular the entire true close successor term

    Σ_(q prime, q>Q_m, η_m≤q−Q_m<t^(4/7)) U_(mq)

and its last-prime continuum are on the new-eligible-core side of this exact boundary. Here U=V_1+V_0/4 and η_m is the arithmetic lower cutoff of real-successor-prime-excess.md when that cutoff is imposed. The unamplified positive short labels cannot be replaced by the eligible new cores from the normalized cutoff amplification: a nonempty stopped descendant has its largest factor removed at the first stripping step, so is itself ineligible. The unresolved signed comparison lies among the genuine new cores, not among these cutoff descendants.

## Uniform true-weight upper bounds

We recall the elementary, per-core growth-bin estimate used in power-cutoff-amplification-and-prime-marks.md. In a bin G≤T_(md)/t<2G, G=2^g, all removed primes lie in (t,(2Gt)^A]. The factor of growth at one sorted insertion with new terminal time u is (1+xu/q)/(1−1/q)≤4. Define

    w_q = min(4,(1+2Gt/q)/(1−1/q))²/q.

Since the total growth F satisfies F≤F²/G and its logarithmic V_0 denominator only increases, arbitrary nonnegative descendant statistics f(d) obey

    Σ_(d in bin) V_0(md) f(d)
       ≤ [V_0(m)/G] ∏_(t<q≤(2Gt)^A)(1+w_q) E_g f.

Under E_g the independent prime indicators have probabilities w_q/(1+w_q)≤16/q. The product is ≪_x A(1+g)^C. Indeed relative to 1+1/q the logarithmic upper correction over t<q≤2Gt is at most 15Σ1/q=O(log(2+g)), and for q>2Gt it is O(GtΣq^(−2))=O(1). The baseline product is O_x(A(1+g)). For V_1 also multiply the product expectation by h+Y, Y=Σ I_q log q/log(Gt), since T_(md)≥Gt. These domination bounds operate on supersets of the actual stopped descendants and retain the exact core m.

For W=tΣ I_q/q, E_g W≪ tΣ_(q>t)q^(−2)≪1/log t by the PNT and partial summation. By independence

    E_g[(h+Y)W] ≤ (h+E_g Y)E_g W
                    +16t Σ_(q>t) log q/[q² log(Gt)]
                 ≪_x (h+A)/log t.

Here E_g Y≪_x A by the first Mertens theorem. Sum (1+g)^C/2^g to prove (1), also for W itself. For instance a bounded Lipschitz test of the distinguished relative pair and last offsets changes by at most O_x(W_j/log t) in unnormalized true moment. The reciprocal amplifier cannot provide order-one smoothing through a typical true-weight path.

## First-order mass of the exceptional displacement

Fix R>4 and put N=Σ_(t<q≤Rt) I_q. In every bin E_g N≪_R1/log t. Events with two or more such primes have mass O_R(W_j/(log t)^2) after summing the bins: count ordered distinct pairs and multiply each product by at most O_R(h+A) for the weighted height expectation. If N=0, use the preceding W bound with lower cutoff Rt; E W and its covariance term now gain 1/R, giving contribution O_x(W_j/[R log t]) uniformly once t is large at each fixed R. Thus only one prime q in (t,Rt] matters to leading order, up to this last tail.

Write W_far=tΣ_(l>Rt,l|d)1/l. On N≥1, the event W_far>(log t)^(−1/2) costs O_R(W_j/(log t)^(3/2)) by independence of the disjoint ranges in every bin. For the height version, sum over the one forced small prime, which adds O_R(1) to Y, and use the same covariance bound for W_far. It suffices to treat q alone on the small range and W_far=o(1). It must exceed Q_m+t by the exact stopping condition. Put z=q/t. Uniformly on 1+x+O(1/t)≤z≤R the final growth and old offsets now satisfy

    T_(md)/t=f(z)+o(1),      f(z)=(1−x/z)^(−1),
    1−v_d/v=x/z+o(1),        1−Δ_d/Δ=x/z+o(1).

Indeed Q_m/t=x+1/t, Q_B≤Q_n=o(t), and t L_d=1/z+O(W_far). Conversely all such subsets with q>Q_m+t and far primes exceeding Rt are valid stopped descendants whenever their cap and terminal horizon are met. The final and intermediate times are <2t for large t, since f(z)≤1+x<2. Thus every far prime passes the stripping test, and the first prime has the already imposed exact test.

For the far reciprocal sums, use all subsets of Rt<l≤t^A for a lower bound on the size cap and all subsets of Rt<l≤(2t)^A for an upper bound. Both products are A(1+O_R(1/log t)) uniformly for A≥1+δ_0, after t is large enough that t^A>Rt. This is Mertens' uniform product estimate. For a normalized reciprocal product the expected far added height Σ_(l|d)log l/log t equals A−1+O_R((A+1)/log t), by Σ_(l≤w)log l/l=log w+O(1). The weighted or unweighted proportion removed by W_far>(log t)^(−1/2) is o_R(1), by the same first-moment and covariance estimates as above. Accounting also for the one marked q, the logarithmic height of md is h+A+o_R(h+A) in weighted mean: the multiplier log t/log T_(md) is 1+O_x(1/log t), and log q/log t=1+O_R(1/log t). No concentration of the height sum is assumed.

Consequently q contributes the leading factor f(z)(x/z)/q times W_j, and its normalized growth must satisfy f(z)≤X/t up to a uniform o_R(1) perturbation. On [1+x,R], f is strictly decreasing and its derivative is bounded away from zero by a constant depending on R,x. The ambiguous moving boundary is contained in an interval of z-length o_R(1). By the uniform cumulative PNT on this compact z-range its reciprocal prime weight is o_R(1/log t), uniformly including endpoint clipping. Relative errors from the far product estimates likewise give o_R(W_j/log t) after summing q. By PNT partial summation the scaled reciprocal q sum tends uniformly in the horizon to

    ∫_(1+x≤z≤R, f(z)≤X/t) [x/(z(z−x))] dz.

The omitted upper tail is O_x(1/R), both in this integral and in the proved moment bound. Let R→∞. Substitution by f, or direct integration of 1/(z−x)−1/z, gives log min(1+x,X/t), including zero when X=t. This proves (2). The rare mass responsible for its nonzero coefficient sits at a prime q comparable to the OLD terminal time and is larger than the original ordered top prime. It does not create infinitely many earlier witnesses or bound the registered discrepancy of the new eligible short edge.

## Even many unordered marks preserve an actual discrete spike

Suppose the distinguished last p of the original label satisfies t/p²→∞, as in bounded-height-multiscale-signed-transfer.md. Let md be ANY positive extension by new primes, without a stopping or height restriction, let t'=T_(md)≥t, and treat p as the distinguished candidate of the parent a=(m/p)d even though it may cease to be largest. The exact inverse formula gives

    s=T_a=(p−1)t'/(p+xt')≈_x p.

Use the full positive continuous short model at a, dropping both prime ordering and the arithmetic lower cutoff. Its weight is bounded above by

    ∫_(0<w<s^(4/7)) U_(a(Q_a+w)) dw/log(Q_a+w)
                      ≪_x s(1+h_a)/[a(log s)²].

Indeed q'=Q_a+w≈s, T'=sq'/w>s and h_(a q')≤h_a+O_x(1). Integrate dw/[w(log(sq'/w))²] by the derivative of log(sq'/w), as in bounded-height-active-parent-net-discrepancy.md. On the distinguished actual child,

    h_(ap)+1/4 ≥ c_x(1+h_a) log s/log t',

and hence the ratio of this entire unordered model to its one discrete U_(ap) is at most

    O_x[(p²/t') (log t'/log p)^3] = o(1).

The last bound is uniform in all extensions because (log z)^3/z decreases for large z and the same expression at t is o(1) whenever t/p²→∞. In particular the old prime remains the unique integer with zero-to-one positive offset on all these parents: p−Q_a=p s/t'→0. At a derivative candidate, when the original arithmetic cutoff holds, clean far-prime lifts at polynomial t' retain it whenever the original terminal e_m is bounded below by a fixed positive power, as in the actual multiscale family (e_(md)=d e_m(1+o(1)) there).

For any fixed k, A>1 and 0<δ<A−1, choose exactly k extra primes in (t^(1+δ),t^A]. Their reciprocal mass tends to (log(A/(1+δ)))^k/k!, since the sum of squares of the individual reciprocal weights tends to zero. All such choices have total Euler loss O_k(t^(−1−δ)), so they are genuine stopped descendants with t'=t(1+o(1)), preserved original cutoff whenever t≤X/2, and total V_0-weight asymptotic to the same positive constant times V_0(m). The k earlier-scale labels cannot be manufactured while p remains ordered, and these arbitrarily high-rank unordered lifts do not control a spike by its own parent continuum. Discrete-versus-continuous cancellation can instead come from different parents without that selected spike, as the actual unmarked multiscale comparison demonstrates.
