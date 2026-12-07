# Logarithmic bound on nearly constant cubic density with the beta integral

Let A_j be finite or infinite ordinary B₃ sets of positive integers. Suppose there are levels K_j>0, positive relative errors ε_j→0 and scale windows 1≤U_j<V_j with V_j/U_j→∞ such that

    |A_j(t)/(K_j t^{1/3})−1| ≤ ε_j        for every real t∈[U_j,V_j].

Then

    limsup K_j³ log min(V_j/U_j, 1/ε_j) ≤ 54/B(1/3,1/3),

where B(1/3,1/3)=∫₀¹[s(1−s)]^{−2/3}ds and log is natural. In particular the right-hand side is about 10.19. The coefficient is the one furnished by the continuous signed-triple packing calculation; no optimality claim over all B₃ constraints is made. The finite forward excursion note gives complementary bounds for integer checkpoint tests with fully explicit constants.

For a family of actual infinite ordinary B₃ rows with positive finite normalized lower and upper limits l_j≤L_j and relative oscillation (L_j−l_j)/L_j tending to zero, this implies

    limsup L_j³ log(L_j/(L_j−l_j)) ≤ 54/B(1/3,1/3).

The case of exactly zero oscillation at a positive level is impossible, as Helm proved in 1996. Thus along such a family the cubic levels themselves tend to zero. This quantitative restriction concerns small relative oscillations. It permits a genuinely oscillating positive lower density for an individual row.

## Uniform pair statistics inside a long flat window

Fix 0<δ<1/2. In real variables define the bounded region

    D_δ = {(x,y): 1≤x+y<2, δ≤x/(x+y)≤1−δ}.

Both coordinates lie in [δ,2]. On any dyadic scale R with [δR,2R] inside the flat window, the measure ν_R=(K_j R^{1/3})^{-1}Σ_{a∈A_j}δ_{a/R} has cumulative counts differing from x^{1/3} by at most ε_j x^{1/3} for δ≤x≤2. To handle atoms at δ, take [δR/2,3R] inside the flat window, as will be arranged below. These measures converge on the required compact region, uniformly in such R as j→∞, to ν(dx)=(1/3)x^{-2/3}dx. In detail, failure of uniform convergence of the integrals below would give a sequence of such scales; uniform distribution-function estimates on [δ/2,3] give weak convergence there, and the boundary rays and lines of D_δ have limit product measure zero. The continuous bounded integrand on that compact region therefore gives

    Σ_{(a/R,b/R)∈D_δ} (a+b)^{-2/3}
        = K_j² [B_δ log(2)/9 + o_δ(1)],

where B_δ=∫_δ^{1−δ}[s(1−s)]^{−2/3}ds. The o(1) is uniform over all the eligible scales. To evaluate the integral use u=x+y and s=x/u, with Jacobian u. Multiplication by (x+y)^{-2/3} gives the factor du/u after including the two ν densities.

## A single short output interval across all those scales

Fix an additional 0<η<1/12. Let T=ceil(U_j), so U_j≤T≤2U_j. At scales R≥4T/δ with 3R≤V_j and 2R≤η T/ε_j, take the above pairs. Write v=a+b. For every v in this range both v and v−T belong to the original flat window. The number of choices of a negative site e in (v−T,v] is at least

    K_j[v^{1/3}−(v−T)^{1/3}−ε_j(v^{1/3}+(v−T)^{1/3})]
         ≥ K_j T v^{-2/3}(1/3−2η).

This follows by integrating the derivative of t^{1/3}, then using ε_j v≤ηT. Also a,b≥δv>T; hence e is larger than both positive sites. The signed output a+b−e lies in [0,T), an interval of exactly T integers. Each integer has at most two ordered proper signed representations in the entire B₃ set. Pairs from disjoint sum ranges [R,2R) cannot describe the same ordered triple. Consequently this one interval supplies the total budget 2T across all the disjoint scales.

Choose R from the powers of two in [4T/δ,min(V_j/3,ηT/(2ε_j))]. Their number, multiplied by log 2, is at least log min(V_j/U_j,1/ε_j) minus a constant depending only on δ and η. Every contributing scale has μ approximation range [δR/2,3R] inside the original window. Combining the preceding two estimates and the signed budget gives

    K_j³ (log min(V_j/U_j,1/ε_j)−O_{δ,η}(1))
       ≤ 18 / [(1/3−2η)(B_δ+o_δ(1))].

The logarithm tends to infinity, so in particular K_j→0. First take the upper limit in j at fixed δ,η; then send η→0 and δ→0, which proves the constant 54/B(1/3,1/3).

For the infinite-row consequence set K_j=(L_j+l_j)/2. For each j the relative deviation eventually stays below, for example, twice (L_j−l_j)/(L_j+l_j), with arbitrarily long late windows, by the definitions of the two limits. Multiplicative constants inside the logarithm contribute o(1) after multiplication by K_j³, and L_j/K_j→1. Repeatedly applying the window theorem to a single row with l=L>0 and errors tending to zero excludes that equality. The same analysis tolerates integer-only hypotheses by rounding t down on sufficiently late windows; the normalized loss from this rounding is O(1/U_j) and can be made smaller than the chosen relative slack for the infinite-row conclusion.

Reference: M. Helm, On the Distribution of B₃-Sequences, Journal of Number Theory 58 (1996), 124–129, DOI 10.1006/jnth.1996.0069.
