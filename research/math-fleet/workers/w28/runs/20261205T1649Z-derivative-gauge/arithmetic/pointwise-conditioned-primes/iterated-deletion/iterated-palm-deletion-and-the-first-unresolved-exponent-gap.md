# Iterating prime deletion to every reachable exponent and the first unresolved gap

Let mu, x, d, h, H=log(1/h), the interval I and the true conditional law Q_h be as in pointwise-conditioned-euler-prime-process-above-30-over-43.md (blob 1c21010ef6c35f3cf1247214bc334372ea70336d). In particular the ordinary CDF has finite positive derivative d at x in (0,1). Put c=30/43.

For positive exponent tuples define G_k as follows. Adjoin 1 to all coordinates strictly below 1, order those coordinates downward, and require each coordinate divided by its predecessor to exceed c. Coordinates at least 1 impose no requirement. The property is open: perturbing finitely many coordinates near 1 adds only ratios near 1 to the chain, and ties have ratio 1. The Q_h ordered distinct-prime factorial moment measures on G_k converge vaguely to the product of dt/t over the k coordinates, for every finite k. This includes configurations reaching arbitrarily small fixed exponents along a finite chain. The exact distinction is the existence of bridging marks, as the stopping law below quantifies.

## Induction for factorial measures on the open domain

For k=1, G_1=(c,infinity). More generally whenever all coordinates exceed c, the preceding pointwise Poisson theorem proves the result. Assume factorial convergence on G_{k-1} at the same fixed center for every bounded conditioning interval of positive length. Near a point of G_k not covered by the preceding case, choose as pivot its largest strictly subunit coordinate alpha. Necessarily c<alpha<1. After removing that coordinate and dividing all others by alpha, the resulting tuple belongs to G_{k-1}. Coordinates equal to alpha become 1. Choose a product neighborhood and a slightly enlarged pivot interval [a,b] compactly in (c,1) so that dividing the nonpivot supports by any number in a slight enlargement of [a,b] stays in a fixed compact subset of G_{k-1}. This is possible by openness and continuity, whether or not coordinates coincide.

Take smooth nonnegative product tests with supports in this neighborhood. Write N'_h for the ordered DISTINCT factorial sum over the k-1 nonpivot slots with these test weights. For a base mask of ratio s, an absent pivot p can be added with odds 1/(p-1). The nonpivot labels are in the base, hence automatically distinct from the added prime, even for overlapping supports. The original unnormalized factorial integral is the expectation of N'_h times the sum over absent p of

    w(log p/H)/(p-1) times 1_{s(1-1/p) in x+hI},

where w is the pivot test. A base contributing to this kernel satisfies s>x and P=s/(s-x) has log P/H near [a,b]. The inverse prime count (2) of signed-moving-prime-flatness-for-the-ordinary-euler-law.md (blob b32e53a74adc26f4117190c6bb56460ce5d919f3) replaces its sum by

    h |I| w(log P/H)/[(s-x) log P] + O(delta_h hY/log Y),  Y<=P<2Y,             (1)

with delta_h=o(1) uniform over the active dyads. Here the supports are fixed and c<a. All labels used lie in a fixed compact exponent band of bounded ordinary expected count. After discarding words with more than K=ceil(C H/log H) such labels, the cost of (1) from occupied pivot sites is covered by O(K log Y/(hY^2)) in delta_h. The ordinary tail expectation of any fixed power of the band count beyond K is O(h^D) for arbitrary prescribed D on increasing C, by the Poisson-binomial tail. This controls its product with N'_h, the bounded unrestricted band odds, or the polynomial-in-1/h supremum of the normalized main kernel. Thus this ordinary truncation introduces o(h) total error.

The required decorated one-sided CDF on this annulus satisfies, uniformly when alpha_v=log(1/v)/H belongs to a fixed sufficiently slight enlargement of [a,b],

    E[N'_h 1_{x<R<=x+v}] = (d C_0+o(1)) v,
    C_0=product over nonpivot slots i of integral w_i(t)dt/t.                   (2)

Condition at scale v using the fixed interval (0,1]. The nonpivot tests in the new exponents are w_i(alpha_v t), whose product support lies in the fixed compact above. Along any sequence alpha_v has a convergent subsequence there. The rescaled tests converge uniformly on this compact; induction bounds its factorial mass by testing a larger continuous cutoff and gives the limit on the convergent tests. Scale invariance dt/t makes their product integral exactly C_0. Multiplying by mu((x,x+v])~d v proves (2), including its uniformity. In particular a contributing pivot dyad has decorated mass O(1/Y), so the absolute errors from (1) sum to O(delta_h h sum_Y 1/log Y)=o(h). Slight enlargement handles the constants in v comparable to 1/Y.

Integrate the main kernel (1) against the measure in (2). Its derivative in v=s-x on the support is O(1/(v^2 H)); its smooth compact support kills the endpoint terms. Stieltjes integration by parts replaces this decorated measure by d C_0 dv at o(1) cost after division by h. The substitution t=log((x+v)/v)/H gives the integral of w(t)dt/t times d C_0. Divide by mu(x+hI)~h d|I|. This proves the desired product integral. Product tests in such neighborhoods determine vague convergence on G_k: they supply uniform bounds for compact sets by covering with finitely many dominating products, then approximate compactly supported continuous functions locally by finite sums of products and a partition of unity. This completes induction. The proof never asserts global moment bounds for tuples crossing a missing link.

## Exact law of the first gap

Fix a working ratio c<r<1. In the actual subunit exponent configuration, adjoin 1 and scan the marked prime exponents downward. Keep the next point if its ratio to the most recent retained point exceeds r. Stop at the first failure or when there are no more points. Let N_h be the number retained. Then for every n>=0,

    Q_h(N_h=n) -> r(1-r)^n.

Given n retained, the n consecutive retained ratios converge jointly to independent Uniform(r,1) variables. In particular N_h is tight and its limiting mean is (1-r)/r. This last statement is the mean of the limiting law; convergence of unbounded finite-h means would require a separate tail estimate.

For n=0 this is the previously proved void probability on (r,1). For n>=1 specify ordered candidate anchors 1>t_1>...>t_n with t_i>r t_{i-1}, t_0=1. They lie above r^n. Their complete retained cluster consists of precisely these anchors if there are no additional marks in (r t_n,1) apart from them. Endpoints at 1 can be ignored by using the open subunit configuration. To get the joint law, weight by a bounded nonnegative continuous test of the anchors and expand this no-extra indicator using the upper and lower Bonferroni sums. For a term with j further distinct labels in (r t_n,1), the entire (n+j)-tuple lies in a fixed compact subset of G_{n+j}: all consecutive ratios are at least r>c after the anchors and extras are sorted, including the possible lowest extra. All boundary hypersurfaces have product intensity zero. The factorial convergence therefore evaluates each Bonferroni coefficient, including duplicate-label exclusion, as for the ordinary Poisson process. Its j-th integral in absolute value is bounded by a fixed anchor integral times (log(1/r^(n+1)))^j/j!, so the two limiting Bonferroni sums converge to the same value. The resulting ordered anchor density is

    exp[-log(1/(r t_n))] product_i dt_i/t_i = r t_n product_i dt_i/t_i

on the specified domain. Setting u_i=t_i/t_{i-1} gives r product_i du_i on (r,1)^n. The limiting probabilities sum to one, giving tightness. The finite-h assertion is for the strict working ratios r>30/43; the argument does not exclude concentration in a layer tending to the critical ratio itself.

The separate low-height countermodel attached to this tree describes what these identities leave unresolved. No conclusion at the original first derivative follows from this stopping law alone.

## Relation to earlier W28 work

The connected factorial chambers and stopped geometric length already appear in `stopped-prime-group.md` (`2628d7f12ff0ee07c1179dbec0914cc843fc11be`). This note gives a second derivation. [Full source comparison](https://github.com/tharunekam/math-work/blob/c00e2856beda5d6ebe7f5583553e138840dec122/PRIORITY.md).
