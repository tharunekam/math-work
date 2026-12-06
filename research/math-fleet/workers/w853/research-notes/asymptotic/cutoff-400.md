# The permanent inequality in all orders at least 400

For n≥400 and every permutation f of the positive distance labels fixing zero, put A_ij=f(|i−j|), D_ij=|i−j| and q=Σ_d(f(d)−d)²/n². The comparison is log(per A/per D)≥q/256. In particular the natural labeling uniquely minimizes the permanent in these orders.

The preceding cutoff-500.md covers n≥500. For the additional 100 orders, the natural normalized permanent is at most 1.195675709. The grouped Cauchy comparison in centered-scale-400-450.md handles positive q through .015 in 186 outward-rounded cells. The least remaining log-budget margin is .0349476. Every nonidentity here has q≥2/499². The centered stochastic comparison covers .015 through .150 in 135 further contiguous cells, with a minimum adjusted lower bound of 1.1998798. The endpoint capacity comparison in mixed-endpoint-capacity.md applies from .149 onward, overlapping the preceding interval. For q=0 the two matrices are identical.

The two source notes give commands, inputs and inequalities. The replay for the small and middle intervals is centered-scale-400-450.json. The high-displacement replay is mixed-endpoint-capacity.json. These are research computations and a mathematical proof at the stated cutoff. Current exact completion through n=20 leaves the unrestricted dimensions 21–399. The original all-orders Lean goal remains open.
