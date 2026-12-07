# A finite-site certificate for orders 51 through 57, at every displacement

Use the predecessor's exact natural scaling enclosure with c=1.000001. The 58–99 individual coarse-cell upper argument fails at several lower sites. The old numerical output remains valid: the public helper returns a global maximum of entry upper bounds, and a global minimum of overlap lower bounds. The following proof works for every n in 51,…,57, every displacement ceiling z≥0 and every interpolation fraction 0≤t≤1. The source returns the original values and adds a mandatory finite proof. The scales of the actual sites and the discrete common row masses are checked independently.

Let S be the true natural stochastic matrix; a_i=n u_i its natural scales. Use the same closed-cell assignment, integers h_bc,s_bc, and coarse bounds L_b,U_b as the 58–99 proof. The individual upper needed here is a_i≤(U_b+.001)/.9999, proved at every site by the corrected trial upper. For all pairs the discrete natural overlap is at least s_bc/10^9+.002. The authenticated inequalities actually give more than .0103 common slack throughout. The finite trial also verifies the same mean-square and site-gradient limits 3.65 and 4.14. The checks of the seven orders include a direct ≥.38 overlap of genuine natural stochastic rows.

### All overlap ceilings

For a call with lower dimension N≤n and squared displacement q≤z, put Λ=t(√(7.3z/N)+4.14z/N). The negative part of row i in the naturally scaled interpolation has mass ≤a_iΛ/2, by signed summation by parts and Cauchy as proved in the 58–99 note. The cost of the additional .001 upper scale allowance for both rows is ≤.001Λ/.9999. For Λ≤1 this is strictly below .002. For Λ≥1, the original coarse pair lower bound is already nonpositive, because s_bc≤10^9 and (U_b+U_c)/(2·.9999)≥1. Both scalar conditions are checked for every coarse cell. Nonnegativity of the true pair overlap completes this range. This argument also covers every cap not used in the stored computations.

### All entry ceilings

Define θ=t√z. For separation d≥1, let A_d=c² max_i w_i w_(i+d), taking w_i to be the natural trial in real units. Let V_s=max_b U_b U_(b+s) for coarse separation s=0,…,255. The actual entry, normalized by n, is at most
```
E(θ)= max_(1≤d<n) A_d min((n−1)/n, d/n+θ).
```
Here the normalization means n times the stochastic-scale entry of the raw matrix. The actual diagonal is zero. The old global entry ceiling, including its outward integer rounding, is at least
```
G(θ)= (.9998)⁻¹ max_(0≤s≤255) V_s min(1,(s+1)/256+θ).
```
Both are nondecreasing, and both are constant for θ≥1. For k=0,…,999 the primary check proves G(k/1000)−E((k+1)/1000)>.024 in every order by outward rational evaluation. This sandwiches all θ in each closed cell. The independent program uses integer fixed-point step proposals in units of 10⁻¹² and recomputes every cell from rational expressions. No individual-reflection, lag, disjointness or energy-pattern assumption is needed in the entry proof.

### Reproduction and copying into the actual primary workflows

In the asymptotic directory install `interpolation-shape.js` and `finite-shape-lower-sites.js` from this packet alongside `finite-shape-sites.js` from the 58–99 packet. Run `node finite-shape-lower-sites.js natural-profile/profile.json` and `python3 -I independent.py natural-profile/profile.json`. The seven order receipts and tightest common and entry margins are retained.

For orders 52–57 the original primary scripts all copy every top-level JavaScript file from the asymptotic base into the run overlay. These are cutoff-52.js line 9, cutoff-53.js line 8, cutoff-54.js line 17, cutoff-55.js line 10, cutoff-56.js line 14 and cutoff-57.js line 19 in their respective finite-energy directories. Their later source overlay lists contain none of the three shared geometry filenames. Order 58–60 similarly copies all top-level JavaScript before generating its order-specific sources. For orders 61–99 the ordinary primary entrypoints load the common module in place. The finite scalar comparisons depending on raw geometry receive precisely the old integers.

The order-51 checkpoint differs: its original replay extracts a frozen derivation archive that contains the old geometry helper. This packet's `replay51.py` is the complete replacement for that checkpoint's `replay.py`. Immediately after archive extraction and before the first geometry consumer it checks SHA-256 and copies each of the three repaired source files from the asymptotic directory. The historical tar stays intact. The default source directory is the parent of the checkpoint directory in the worker tree; a separate checkout can pass `--geometry-source PATH`. Use `--part geometry` for the exact intake geometry while leaving current energy work to its owner.

Affected quantities include the zero, .045 and .150 calibration entries, scale and cut checks at every cap in the generated capacity and reflected-block ladders, full-odd and orphan conditionals, any energy-local substitution of a smaller cap, and their direct and mixed-cell consumers. This four-real-variable proof covers all valid choices of n,N,z,t including dynamically generated thresholds; it is stronger than a finite list of calls. Individual remaining integer shells and the original Lean goal are outside the scope of this statement.
