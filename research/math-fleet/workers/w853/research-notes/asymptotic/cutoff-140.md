# Unrestricted path-band permanent comparison in orders 140 through 169

Let D_ij=|i−j| and A_ij=f(|i−j|), where f(0)=0 and f permutes 1,…,n−1. Set q=n⁻² sum_d(f(d)−d)². For all 140≤n≤169,

    log(per(A)/per(D)) ≥ q/256.

The result is strict for every nonidentity f. The identity has equal matrices. The smallest possible positive q exceeds .000010 throughout this interval.

This proof extends cutoff-170.md. It uses the signed natural autocorrelation, an upper bound on the Frobenius norm of the increment covariance, and a degree-five signed Wick contraction; see signed-natural-lags.md. The capacity and small-displacement scaling estimates use the sharp one-dimensional Nash bound in nash-prefix-square.md. The latter also records the overlap fallback on the scale continuation.

The finite odd natural trace lies between .256 and .257, whereas the total second trace is at most .31120. Thus the natural even norm is at most .235. The certified odd trial has mean square ≥.178 and has natural residual at .5 of at most .000030 times sqrt(n). Its distance bound ensures a natural odd eigenvalue within .000030/sqrt(.178) of .5. Its Rayleigh quotient exceeds .498, and the squared trace bound .257 leaves every other odd eigenvalue below .1; consequently this eigenvalue is the leading one and the whole natural norm is at most .501. The preceding Temple bound uses the enlarged natural maximum 2.544. The other natural statistics are replayed on each order, with edge≤1.093 and mean a⁴≤16.43. The natural normalized permanent lower is 1.1610546 and its upper is 1.199535523.

The natural signed cubic omitted-minor certificate at c259295207e1fbea7bc70f9c4a9c23cf12a100b2 (natural-omitted-cubic-125-169.json, blob 204081ad3a0f59f413658f2c400108477e015224) supplies independently calibrated bounds K₁≤3.983, K₂≤13.210, and half-range≤6.100. The wrapper checks every required row against that earlier certificate.

The small Taylor comparison spans [.000010,.0235] in 320 cells, with worst slack .0151475. The 170 signed medium cells span [.0235,.145]; their weakest capacity-adjusted stochastic lower is 1.2000902. Fourteen capacity and overlap cases complete the proof. The initial uniform .625-scale bound applies from .475 and the final two static thresholds are .146 and .145. The medium capacity term used above q=.017 is at least 1.208q, and the small proof has at least 1.235q from .010 to .0235. All positive-pair lower factors use order 169 while upper and adverse factors use order 140.

Run `node cutoff-140.js natural-profile/profile.json` in the W853 asymptotic directory. Together with disjoint finite verification through 21 and the earlier proof from 170 upwards, the residual unrestricted interval is 22 through 139.
