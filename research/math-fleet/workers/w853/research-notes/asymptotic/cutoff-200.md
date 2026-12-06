# All distance-label permutations, orders 200 through 219

For the n-by-n path matrix D_ij=|i-j|, let A_ij=f(|i-j|), where f(0)=0 and f permutes the positive distances. Put L=sum_{d=1}^{n-1}(f(d)-d)^2 and q=L/n². For every 200≤n≤219,

    log(per(A)/per(D)) ≥ q/256.

This gives strict inequality for every nonidentity f. An identity permutation has q=0 and equal matrices. With the earlier unrestricted bounds, and the separate finite proof for n=21, the remaining unchecked unrestricted orders are 22–199.

The comparison uses cutoff-220.md and its underlying exact expansion, with the interpolation and moment improvements proved in continued-even-resolvent.md and path-assignment-dual.md. Every natural field in the cutoff is checked at each of the twenty orders. The trace bounds are [.31087,.31094] and [.06519,.06523], respectively. In moment log-convexity for all orders 200–219 the ratio uses .06519/.31094. Power-sum input, sector Fourier and omitted-coordinate tests are evaluated on these specific orders. The natural stochastic normalized permanent is ≥1.1735608 and ≤1.196390744.

The capacity interpolation is evaluated at both row-target and path perturbation parameters as in the predecessor. A 64-step continuity argument now bounds the reflection-symmetric scales even when a single coarse oscillation estimate cannot initialize a useful resolvent. Each step retains its verified bounds throughout that step, as detailed in continued-even-resolvent.md. Nine static comparisons suffice. Seven consecutive shelves have lower q boundaries .400, .350, .300, .230, .180, .150 and .145, starting at .470. The universal scale bound covers q≥.470. Two further weighted capacity estimates give a coefficient of at least 1.2417845 on [.130,.145] and 1.2398843 on [.010,.018].

For the Taylor comparison, the full- and sector-specific sine seminorm bounds are .224292496, .118620965 and .107688207. The centered natural cofactor first derivative uses K1=5.376, K2=18.214 and full second-minor half-range 7.549. There are 294 small cells through .018; the least slack is .0137322. Since the minimum nonzero L is two, q≥2/219²>.000010 here.

For the signed middle comparison the new finite assignment dual controls p=2,...,8 for each entire row and for the global row average. Apply it on these three scales, with eligibility rechecked in every displacement cell:

| Upper q | Scale interval | Row second moment | Global second moment |
|---:|:---|---:|---:|
| .028 | [.98,1.01] | .427 | .346 |
| .080 | [.96,1.02] | .462 | .379 |
| .145 | [.94,1.04] | .524 | .438 |

The predecessor still estimates row moments through degree 24 from exact signed first-order transport, recalibrated on every order 180–219. For a fixed degree, take the least eligible bound on the actual entry moment before charging actual signed chains and contracted loops. Use the global second moment for the signed Frobenius norm, retaining h≥R2/D in the finite diagram bound. The high Gaussian tail may take the positive marginal covariance |B| of the real signed matrix. It then has exactly its Frobenius and operator norms, and its trace is bounded by that of the older common Fourier majorant. The explicitly signed cubic and quartic expressions improve the adverse estimates at those degrees. For all paired lower terms use upper dimension 219, while each adverse multiplier uses lower dimension 200. The full 148 closed cells from .018 through .145 give least adjusted lower 1.1975108. Run `node cutoff-200.js natural-profile/profile.json` from the worker asymptotic directory.
