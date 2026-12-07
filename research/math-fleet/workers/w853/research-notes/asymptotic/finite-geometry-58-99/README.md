# Finite-site certificate for distance-band geometry in orders 58 through 99

The original geometric entry uses a continuous 4096-knot profile and multiplicative logarithmic error .0001. The cited `natural-profile/natural-finite-scales.md` establishes that premise from order 100 in its finite range. At n=61 the central interpolated value is exactly 2.541935. The genuine central scale exceeds 1.0002 times that number, as the integer enclosure below proves. This finite repair proves the needed geometry at its actual inputs without that premise.

The replacement `interpolation-shape.js` calls `finite-shape-sites.js` whenever its lower dimension N is in [58,99]. Keep both modules next to the original cutoff entries. Other threshold domains use their respective previously supplied hypotheses. The repair leaves the declared geometric bounds numerically identical for every old call in this range. Its explicit lower bounds apply to every actual dimension 58≤n≤99 with N≤n. Dimensions n≥100 are already covered by the applicable finite-interval or large-order continuous-profile comparisons.

### Natural scales

Let a_i=n u_i be the natural symmetric stochastic scales, so S_ij=a_i a_j |i−j|/n² has row sums 1. Let w_i be a proposed a_i. Direct integer calculations verify each uncorrected row sum lies in [1−ε,1+ε], ε=10⁻⁸. Every pair of independently row-normalized trial rows has overlap at least B=1/8. This follows by bounding their unnormalized sum of entrywise minima below by B(1+ε). Let v_i=a_i/w_i, X=max v/min v and R=(1+ε)/(1−ε). Row equations at the extrema give X≤R[1+(1−B)(X−1)] by the bound on the difference of expectations of v under two normalized rows. Thus X≤RB/[1−R(1−B)]. The equations at each extremum also give (min v)(max v) between 1/(1+ε) and 1/(1−ε). The two rational comparisons X/(1−ε)≤c² and X(1+ε)≤c² give c⁻¹w_i≤a_i≤cw_i with c=1.000001. The positive symmetric scaling exists by full indecomposability of the zero-diagonal, positive-off-diagonal path at n≥3.

Group the profile array into 256 bins. Write U_b, L_b for the largest and smallest of the 16 tabulated values in bin b, increased or decreased respectively by .000480 in real scale units. Assign midpoint (i+1/2)/n to its closed bin b(i). At an exact interface use the incident bin with larger U. Define the integers
```
h_bc = floor(10^9 L_b L_c max(0,|b-c|−1)/256²)
s_bc = sum_k min(h_bk,h_ck).
```
The certificate proves directly for every actual site and pair, as inequalities of rational numbers,
```
a_i ≤ U_b(i)/.999900,    sum_k min(S_ik,S_jk) ≥ .38,
sum_k min(S_ik,S_jk) ≥ s_b(i),b(j) / 10^9,
sum_i a_i² ≤ 3.65 n,       n |a_i−a_(i+1)| ≤ 4.14.
```
For the overlap it suffices to use the trial matrix divided by c²; for the scale comparisons use the appropriate upper/lower trial endpoints. The first two tests use the displayed algebraic definitions of U,L, without estimating a relative error of a_i versus a continuous profile. The discrete overlaps dominate even the coarse sums *before* the older quadrature subtraction and multiplicative discount. Across all the integer test pairs the smallest surplus exceeds .01006.

### All displacements, all intermediate matrices

Let δ_d=f(d)−d, L=Σδ_d²≤z n² and 0≤t≤1. Write T_ij=a_i a_j(d+tδ_d)/n² with d=|i−j|, δ₀=0. The positions in the selected closed bins obey d/n≤(|b(i)−b(j)|+1)/256. Since |δ_d|≤n√z and d+tδ_d≤n, the stated upper on a_i and .999900²≥.999800 imply the entry ceiling in `interpolation-shape.js` directly.

For row i put c_d=Σ_{|j−i|=d}a_j for d≥1. Then Σ c_d²≤2Σ a_j²≤7.3n. Put P_d=Σ_{e≤d}δ_e. These sums are nonnegative, their last term vanishes, and ΣP_d=L/2 by Σ f²=Σ d². Every site surviving from d to d+1 changes its scale by at most 4.14/n. Lost sites have positive weight, so c_d−c_{d+1}≥−2(4.14)/n. Summation by parts and Cauchy give
```
sum_d δ_d c_d ≥ −4.14 L/n,
sum_d |δ_d| c_d ≤ sqrt(7.3 n L).
```
The total entry loss of row i is (t a_i/(2n²))Σ_d (|δ_d|−δ_d)c_d, at most (t a_i/2)[√(7.3z/n)+4.14z/n]. Losing mass in either of two rows decreases their common overlap by at most the sum of their losses. Inserting a_i≤U_b/.999900 and N≤n proves the exact one-sided rounding and the pairwise overlap floor used in the original helper; subtracting its further positive quadrature budget is harmless. The argument covers every cap and fractional interpolation parameter in the unchanged callers at once.

### Reproduction and scope

In the asymptotic source directory, run `node finite-shape-sites.js natural-profile/profile.json` to reproduce the site certificate. The independent program `python3 -I independent.py natural-profile/profile.json` uses integer square-root fixed-point iteration at precision 10¹² in place of the JavaScript floating proposal at precision 10⁹. It recomputes every checked inequality, including the finite scale oscillation bound, row normalizations, coarse geometry, true-scale change per site and the central counterexample. The raw proposals may differ; both are enclosed by separately checked rational intervals.

The order 58–60 entry also uses this helper in calibrate-58.js and its generated block and capacity checks. The other affected primary entries are cutoff-61 (orders 61–63), cutoff-64, cutoff-65 (65–66), cutoff-67 (67–69), cutoff-70 (70–79), cutoff-80 (80–89) and cutoff-90 (90–99). Each checks the zero-, .045- and .150-displacement geometry and passes the helper into the matching capacity and reflection programs. Orders 61–69 share cutoff-61-capacity. They also share cutoff-61-block, except order 64, which uses cutoff-64-block. The later three ranges use their own numbered capacity and block routines. All these callers receive the original numerical geometry; only its finite-order proof changes. Other analytic inputs and Lean verification are separate.
