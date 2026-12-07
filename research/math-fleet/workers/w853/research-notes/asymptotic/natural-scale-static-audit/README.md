# A static natural-scale certificate from order 100

Let Dᵢⱼ=|i−j| at sites 0,…,n−1 and let S₀=diag(a/n) D diag(a/n) be its symmetric stochastic scaling. The bounds below use the published 4096-integer profile, Git blob 36d5c15ee8cc58f4d54551167143064e359cc371. Run `node natural-scale-audit.cjs /path/to/asymptotic`. The geometry helper is 4abdd2677f93e91cd31a56d5c010e64dd745f380. All comparisons after proposal generation are integer inequalities.

## Scaling a trial matrix by two extrema

For a strictly positive symmetric scale proposal sᵢ, let T=diag(s/n)D diag(s/n), with row sums in [l,r]. Let B lower-bound the overlap of every two row-normalized rows, i.e. the sum of their pointwise minimum. Write vᵢ=aᵢ/sᵢ and X=max v/min v. At the maximum and minimum, the two stochastic row averages of v differ by at most (1−B)(max v−min v), and each average is at least min v. The scaling equations therefore yield X≤(r/l)[1+(1−B)(X−1)]. If the resulting denominator is positive,
\[
 X\le X_*={r B\over l-(1-B)r},\qquad
 (r X_*)^{-1/2}\le v_i\le(X_*/l)^{1/2}.
\]
This argument applies directly to the actual scale, whose existence and uniqueness follow for n≥3 by minimizing ∑_{i<j}[Dᵢⱼ exp(tᵢ+tⱼ)−(tᵢ+tⱼ)/(n−1)]. Every summand has bounded sublevel intervals and a finite lower bound. The pair sums jointly control every variable by 2tᵢ=(tᵢ+tⱼ)+(tᵢ+tₖ)−(tⱼ+tₖ). The objective is therefore coercive and strictly convex, and its gradient equations are the stochastic scaling equations.

## Individual orders

For 100≤n≤2999 the code takes the symmetric integer proposal in units of 10⁻⁹ and proves every row residual ≤10⁻⁸ by prefix summation. All proposed coordinates are at least one. For any two rows, partition the columns according to the smaller distance. The sum over k distinct columns of any row's distances is at least floor(k²/4), since distance zero occurs once and any positive distance at most twice. Hence any two trial rows share raw mass at least (n²−4)/(8n²); the verified normalized overlap is at least .12. The two-extrema lemma proves the multiplicative factor 1.000001.

The program compares this interval directly with the extrapolated piecewise-linear profile g at every actual site midpoint. The worst factor upper is 1.000092844564 at order 100. It checks 1.075<aᵢ<2.56, a₀<1.10, n max|Δa|<4.14 and n⁻¹∑aᵢ²<3.65. It computes exact second row moments by reflection: if A=n⁻¹∑aᵢ² and F=n⁻¹∑aᵢ²(xᵢ−1/2)², then n∑ⱼS₀,ᵢⱼ²=aᵢ²[A(xᵢ−1/2)²+F]. All finite maxima are below 1.391. To find the largest entry in linear time per dimension, take the upper envelope of the lines aᵢ(j−i) for all i in the left half of the proposal, with monotone slopes checked. Reflection represents every ordered pair using one such i<j. Terms with i≥j are nonpositive. Multiply each maximum by aⱼ and apply the two-coordinate scale enclosure. The checked upper is 1.724 for n max S₀,ᵢⱼ.

For 100≤n<150 all natural pair overlaps are evaluated directly with the scaled integer product lower. The smallest lower bound is .424426972901. For n≥150 the cutoff-150 zero-displacement geometry expression at parameter N=150 gives .380898905. It increases as N increases. Its integral and scale justification is given below.

## One static bound for every n≥1000

Write g for the piecewise linear function through the fine midpoints, extrapolated linearly to both endpoints, and I(x)=∫|x−y|g(y)dy. Exact interval integrals of g and yg evaluate I at each knot. The maximum of |gI−1| at knots is 793415444594688/1610612736000000000000. The verifier checks the actual variation and maximum slope from the integer knots, including the extrapolated endpoints. The slope satisfies |g′|<4, its total variation is <18, g lies between one and 2.55 and its total variation is <2.945. The linear and step profiles differ by ≤.00048. On a knot interval, |(gI)″|≤2·4·2.55+2·2.55²<34, which gives additional linear interpolation error at most 34/(8·4096²).

For each fixed x the derivative variation of |x−y|g(y) is at most 2TV(g)+TV(g′)+2g(x)<29. Midpoint quadrature of a function with derivative variation V costs at most V/(8n²), by linearity from the truncated-linear unit derivative jump. Multiplying by g(x) bounds all trial row residuals. The outward absolute residuals are .000009989688 at n≥1000 and .000001773022 at n≥3000.

For clarity, the overlap computation can be applied to the trial g independently of any true-scale estimate. For the pair of sites x,z compare F(y)=g(y)min(g(x)|x−y|,g(z)|z−y|) to its piecewise constant 256-bin lower integral. On a bin use the minimum of the step heights minus .00048 and the minimum bin separation; this lies below the true kernel for every pair of points in the bins. The midpoint error is at most [4·2.55+2.55²]/(4n), since F is Lipschitz with that constant. The published zero-displacement shape routine multiplies the resulting bound by .9998, an extra decrease when applied to the trial itself. Before that factor it floors the nonnegative integral bins and rounds the quadrature loss up. The resulting raw overlap exceeds .404556047 and .407339240 respectively. Dividing by the upper row sum still leaves B≥.38. The two-extrema lemma now gives
\[
 E^{-1}g(x_i)\le a_i\le E g(x_i),\quad
 E=1.000040\ (n\ge1000),\qquad E=1.000008\ (n\ge3000).
\]
In particular this proves both of the earlier log-scale barriers and the lower factors used in the shape expression. For 150≤n<1000, the already proved finite pointwise factor 1.000093 suffices: its reciprocal square exceeds .9998. For all n≥100 use of 1/(1−.0002) for the upper product factor is valid. Consequently the same geometry procedure gives an upper of 1.723873082 for the true normalized entry throughout its cited zero-displacement upper range.

The derivative of the true scales requires a separate estimate. On the left half set x=(i+1)/n. Subtract the two neighboring inverse-scale equations and pair reflected sites. This gives exactly n|aᵢ₊₁−aᵢ|=aᵢaᵢ₊₁ n⁻¹∑_{j=i+1}^{n-i-2}aⱼ. This sum is a full midpoint grid on [x,1−x]. If x is in fine cell k with step value vₖ, the product of the two scales is at most E²(vₖ+.00048+2/n)². The sum is at most E[2∑_{j=k}^{2047}(vⱼ+.00048)/4096+18/(8n²)], using the derivative variation of g. The central even pair has zero difference. Maximizing over k certifies the uniform slope bound 3.932071 for n≥1000 and 3.926397 at n≥3000.

For the two square moments, the derivative variations of g² and (x−.5)²g² are less than 116 and 65. For the second bound use 116/4+2TV(g²)+2(2.55)² and the checked reflection and monotonicity of g on its half interval. Integrate the upper step values (vₖ+.00048)²; the central second moment of a fine constant-height cell includes its midpoint value and the within-cell variance 1/(12·4096²). Add midpoint errors 116/(8n²),65/(8n²) and multiply by E². The two bounds at 1000 are A≤3.645933865507 and F≤.180013589752. Maximizing the reflected row polynomial yields n maxᵢ∑ⱼS₀,ᵢⱼ²≤1.392657746373. The identity tr((J−S₀)²)=2AF−1 gives ≤.312635286257. The corresponding bounds at 3000 are 1.392456091274 and .312409982825.

These are the natural-scale, geometry and row-statistics inputs. They do not by themselves establish the signed-minor dispersion, angular bounds, or the normalized permanent at any relabeling.
