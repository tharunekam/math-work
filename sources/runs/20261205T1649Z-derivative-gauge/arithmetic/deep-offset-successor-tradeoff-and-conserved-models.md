# How far a genuine successor excess can be displaced into small offsets

Assume a hypothetical finite positive derivative at fixed real 0<x<1. Use the original ordered prime successors A to Ap, s=T_A, Q_A=1+xs, w=p−Q_A, terminal time sp/w≤X and the original full unclipped real last-prime model with arithmetic lower endpoint η_A. Fix the registered short exponent θ=4/7 or the limiting θ=17/30. For any fixed B≥0 split the short sum into middle s^(−B)≤w<s^θ and deep 0<w<s^(−B), in both true and real sums, keeping the corresponding original restrictions. D and J have the indicated terminal test V_0(Ap)f(h_(Ap)), and S_f(X) is its ordinary eligible core sum through the same horizon. Put a=1/(B+2).

* For f(h)=h and every 1≤ρ<(B+2)², a constant c_(B,ρ)>0 satisfies

      (D_middle−J_middle)+(D_deep−ρJ_deep) ≥ (c_(B,ρ)−o(1)) S_f.          (1)

  At ρ=(B+2)² the same lower bound holds with c=0. Thus exact matching of the middle up to o(S_f) would require true deep excess at every strictly smaller multiplier.
* There is a fixed positive, polynomial-growth height test f_B for which (1) holds at a multiplier ρ_B with log ρ_B=B log B+O(B) as B tends to infinity, and with an absolute positive c. Its degree depends on B; the horizon tends to infinity with B held fixed. The normalization is its own S_(f_B), without requiring bounds on higher moments relative to the original U. The result is a tradeoff, and does not assume actual matching on the whole middle.
* For each finite B a conserved scalar model on finite heights can match the continuum exactly at ALL w≥s^(−B) in the asymptotic scalar coordinates, placing every inflation strictly below this depth. It has finite moments of every order. Among all such models with a uniform multiplier on the deep component, let ρ_min(B) be the infimum of multipliers allowing a probability with every polynomial moment. Then

      log ρ_min(B) = (1+o(1)) B log B.                                    (2)

  The same asymptotics hold if the deep density can vary below its stated uniform cap, provided the rest equals the true scalar continuum. This is an obstruction to disproving a finite derivative from fixed-depth scalar comparisons alone. It does not produce Euler labels, primes, or a derivative example.

## From the Euler sums to a two-piece scalar tariff

Write t=1+h. On h≥1 let

    Kf(h)=(1/t)∫_1^t f(y)dy,       M_B f(h)=(1/t)∫_1^(at) f(y)dy,

with the second integral zero if at≤1. Then the left side of (1) is at least

    Σ_eligible V_0(A) [f−Kf−(ρ−1)M_B f](h_A) − o(S_f).                 (3)

This formula works for any fixed positive piecewise-smooth f comparable to (1+h)^j on h≥1 for an integer j≥0, with bounded logarithmic slope |(1+h)f'(h)/f(h)| where differentiable, continuous at the finitely many knots. Extend constantly to heights below 1 for the scalar comparison. Replacing f(h)=h there by h in the true expression makes only o(S_f) difference on large eligible labels since h≥1−o(1).

Here are the dependencies and uniformity details for (3). Each eligible terminal has one ordered incoming last prime, apart from bounded initial terms. Its parent is earlier in time. Subtract the long true sum and compare it from above with the full long continuum. As in scalar-height-successor-balance-and-barrier.md, on any fixed-ratio w interval above s^(17/30+ε) the short-interval PNT compares the primes with dp/log p. Weights vary by relative O_f(δ) on bins of ratio 1+δ, uniformly over parent heights by bounded logarithmic slope, V_0(Ap)=s/[Aw log²(sp/w)], and h_(Ap)=log(Ap)/log(sp/w). Single partial endpoints cost O_f((1+h_A)^j V_0(A)/log s) by the one-class interval sieve. At θ=17/30 use the same upper on dyadic w bins in the extra strip up to s^(17/30+ε), costing O_f((ε+1/log s)(1+h_A)^j V_0(A)); then let ε decrease. True ordering and the terminal cutoff only reduce the needed upper.

In u=log s/log(sp/w), the relative real raw density is (log s/log p)(p/Q_A)du. It is 1+O_x(1/log s) for w≤s/log s and bounded otherwise on a remaining u interval of length O_x(loglog s/log s). The real lower endpoint is u_min=1/(1+h_A)+o(1) uniformly: η_A=a_x/[(A/s)log(4As)] makes its reciprocal 1+h_A+O_x((loglog s+log(2+h_A))/log s). The deep cut is u=a+O_x(1/log s), the top cut u=1+O_x(1/log s). Intersect these ranges, using the positive part when the deep integral is empty. Replacing h_(Ap)=u(h_A+log p/log s) by u(1+h_A) costs o_f((1+h_A)^j) in each parent row, including when h_A is large, by the relative slope condition. Moving each endpoint by o(1) gives the same absolute error bound. The replacement of enlarged real rows by eligible rows incurs o(S_f): any extra parent A has q=P⁺(A) comparable to s; deleting it gives t'=T_(A/q)=s(q−1)/(q+xs) comparable to s, t'≤X, q comparable to t'. Its weighted parent cost is O_f(V_0(A/q)(1+h_(A/q))^j/q). At each base the reciprocal q sum in that fixed-ratio interval is O_x(1/log t'). The remaining bases have P⁺≤C_x t'; their full weighted pool through X is O_(x,j)(1+S_f(X)) by (1) of sharp-unrestricted-core-gauge-and-marked-pairs.md. The extra 1/log t' gives o(S_f) by first removing bounded t'. The same pool estimate sums the row errors. All bounded starting parents or enlarged rows have finite total here, the finite derivative gives S_f→∞, and h_A≥1−o(1) on large positive rows by the cylinder bound. This proves (3) with the original horizon, for each fixed B and f. The two W28 papers cited here are unpublished inputs. For the long interval PNT see Guth and Maynard, https://arxiv.org/abs/2405.20552 .

For f(h)=h the gap in (3) is exactly

    [(t−1)²−(ρ−1)(a²t²−1)_+]/(2t).

At ρ=a^(−2) its numerator for t≥1/a is (at−1/a)² and below that range it is (t−1)². Strictly below a^(−2) positivity is uniform relative to h: the continuous ratio is strictly positive for finite h≥1 and has positive limit at infinity. This proves the first assertion. For any f comparable to 1+h no strictly contracting global scalar test is possible when ρ≥1+a^(−2), since the ratio of the image of h to h at infinity is κ=[1+(ρ−1)a²]/2. For fixed m the m-fold iterate has limiting ratio κ^m by integration and boundedness relative to 1+h. Comparison of its iterates with a strictly contracting test would force κ<1.

## A polynomial terminal weight with factorial-scale discrimination

Define F(h)=exp(h) for 1≤h≤16. Extend log F continuously and affinely on each [k,k+1], integer k≥16, with slope log((k+1)/4). Its slopes are nondecreasing and ≥1. Put H=ceil(B)+20, j=ceil(H log((H+1)/4)). Define f=f_B to equal F up to H and F(H)(h/H)^j above H. It meets all conditions of (3), and the elasticity h f'(h)/f(h) is nondecreasing across all smooth pieces and jumps, becoming the constant j beyond H.

We claim Kf/f≤e/3 globally. On h≤15 its exact value is (e−exp(1−h))/(1+h). For 1≤h≤2 use exp(1−h)≥2−h; for h≥2 drop the subtracted term. Both estimates give ≤e/3. For 15≤h≤16, the integral of F to h+1 is ≤F(h+1) by its lower unit logarithmic slope, and F(h+1)/F(h)≤17/4. For 16≤h≤H−1, the same argument bounds the ratio of Kf to f by (floor(h)+2)/[4(1+h)]. On H−1≤h≤H the logarithmic slopes up to h+1 are at least 1 and at most j/H, so the quotient is ≤exp(j/H)/H. On h≥H, integrate the polynomial tail exactly and bound the part below H by F(H). This gives

    Kf(h)/f(h) ≤ 1/(H+1)+(1+1/H)^j/(j+1)
                ≤ 1/(H+1)+exp(j/H)/(j+1).

Since H≥20, exp(j/H)≤exp(1/H)(H+1)/4, and both last displayed bounds are <e/3. This verifies the claim including the splice.

For h≥B+1 put y=a(1+h)≤h. The ratio f(y)/f(h) is nonincreasing there: its logarithmic derivative is the elasticity at y divided by 1+h minus the elasticity at h divided by h. Hence f(y)/f(h)≤f(1)/f(B+1). For all y≥1 we have ∫_1^y f≤(1+y/(j+1))f(y), using the lower unit slope up to H and the exact power integral beyond it. Consequently

    M_B f(h)/f(h) ≤ [1/(B+2)+a/(j+1)]f(1)/f(B+1)
                   ≤ 2e/[(B+2)F(B+1)]

on its support, and the quotient vanishes off it. Choose

    ρ_B = 1+(1−e/3)(B+2)F(B+1)/(4e).

Then Kf+(ρ_B−1)M_B f≤[1−(1−e/3)/2]f. Equation (3) proves the actual Euler tradeoff with c=(1−e/3)/2. The defining product for F gives log F(B+1)=B log B+O(B), by summation of log k or Stirling's formula. In each application j and the terminal weight are fixed as X grows. The moments used to normalize this inequality are not asserted comparable across B.

If an invariant probability of all polynomial moments matches the full ordinary kernel outside the deep part and has intensity at most ρ_B times the ordinary deep kernel within it, integrate the strict inequality against that probability. The integral of f is finite and nonzero, contradicting invariance. Thus (2) has the stated lower bound, including for variable deep multipliers under a uniform upper cap.

## Conserved examples with a deep-only anomaly

Take L_ρ=K+(ρ−1)M_B, ρ≥1, and truncate every target integral to [1,R]. These are positive compact operators on C[1,R] by equicontinuity of indefinite integrals with moving endpoints. Their spectral radii vary continuously with ρ≥1, by multiplicative comparison of the positive densities 1 and ρ and the norm formula for their powers. At ρ=1 the radius is ≤e/3 by the test just proved. We exhibit a single finite ρ_hi producing radius >1 for every sufficiently large R.

Put d=1/log(B+exp(2)), v=1−d and I_i=[1+i v,1+i v+d]. Choose n=max(1,ceil(((B+2)(1+d)−2)/v)). From every h in I_i the ordinary step reaches all of I_(i+1), up to null endpoints. From I_n the deep step reaches all of I_0 since a(2+n v)≥1+d. Set C=2+n v+d. For R≥C every transition on this cycle has lower density 1/C, with the return density ρ/C. Thus L_ρ^(n+1)1_(I_0)≥ρ(d/C)^(n+1)1_(I_0) for the truncated operator. Iterating and dominating the indicator by the continuous constant function proves radius >1 at ρ_hi=2(C/d)^(n+1). This works even for the initial bounded B. As B increases, n=B+O(B/log B), C=O(B), and log ρ_hi≤B log B+B loglog B+O(B).

For every such R choose a crossing at radius one, 1<ρ_R<ρ_hi. Compact positive-operator Krein–Rutman, including its dual statement, gives a probability μ_R on [1,R] invariant for the truncated operator (the positive eigenfunctional at its nonzero spectral radius). Here only the compact theorem is used; see e.g. the references in doi:10.3934/dcds.2020054. For each fixed B and all sufficiently large integers k, the ratio L_(ρ_hi) h^k/h^k tends at infinity to [1+(ρ_hi−1)a^(k+1)]/(k+1)<1. Thus L_(ρ_R,[1,R]) h^k ≤c_k h^k+C_k uniformly with c_k<1. Invariance gives bounded kth moments uniformly in R, for every such k, hence all lower moments and tightness. Pass to a subsequence R→∞ with weak probability limit μ and ρ_R→ρ. For compactly supported continuous tests the kernel image is bounded continuous and vanishes at infinity; the target truncation has no effect once R exceeds the support. Weak convergence passes the identity to μ, and equality of finite measures extends it to bounded measurable tests. Truncating powers gives every finite polynomial moment by the uniform bounds. This supplies an all-moment model with a constant deep-only multiplier ≤ρ_hi. Together with the previous lower estimate it proves (2), for both constant and variable caps.

In terms of the scalar transition y=u(1+h), the ordinary part here is exact on u≥1/(B+2), the image of w≥s^(−B) at fixed logarithmic exponents. Its conditional law on any independently adjoined finite prime-residue marks may be precisely their prescribed probability law there. In particular the independent common-divisor comparison in shifted-common-divisor-law-for-short-successors.md on positive-power offsets introduces no inconsistency with this abstract model. For the particular matched packet of bounded-height-multiscale-signed-transfer.md, both terminal sides satisfy T≤p^L and w≤1 with p comparable to s; hence w=sp/T≳_x s^(2−L). Taking B>L−2 puts the packet's full offset window in the ordinary part. Subtracting its clipped actual and real measures, whose difference is o(S_f), does not alter (1). The matching for each fixed f_B follows by uniform polynomial approximation on the packet's bounded terminal heights and its fixed-moment formulas, with the raw packet bounded by O(S_0). The countermodel only preserves projected intensities and allows matched submeasures in its ordinary component. It does not construct the arithmetic packet's distinct prime labels or their distribution among parents.

The larger-offset signed difference, or an independent upper on the genuinely deep actual successors, is still required for a contradiction at a finite nonzero derivative.
