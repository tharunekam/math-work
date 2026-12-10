# Uniform marked-row Fourier tails and low-influence prediction at positive priced surplus

Written mathematics with exact finite replay (not a kernel proof). Unlike rooted_row_density_laws.md, the marked direction here can be adversarially selected even from a vanishing exceptional set. Unlike guard_adaptive_query_capacity.md, the predictor need not be a decision tree; arbitrary bounded functions with small normalized Dirichlet energy are controlled. The hypotheses are near-optimality at a fixed nonnegative vacancy price and, for the asymptotic obstruction, hypothetical positive limiting priced surplus.

Let H be square-free on Q_n, n>=3, P=p-lambda*v, and L_d(lambda) the maximum score at dimension d. Fix i and identify its physical edge row with f:{0,1}^{r}-> {0,1}, r=n-1, mean g=p_i. For 2<=m<=r choose a uniform m-subset J of transverse directions and uniform fixed bits on its complement. Let Q=E[f | J, fixed bits], the conditional mean on that subface. The two data layers obtained by freezing i have dimension m. Write A_J for L_m(lambda) minus the mean of their two priced scores, and A=E A_J.

The exact mean data score, by uniform face restriction in the two i-facets, is
\[
 \mathbb E(P_{\rm data})=\frac{np-p_i}{n-1}
                   -\lambda\frac{nv-2b_i}{n-2},
\]
where b_i is the fraction of mixed squares incident to i that are vacant. Indeed the remaining edge and square direction sets are uniform; the formula is valid even at m=2. Thus
\[
 0\le A=L_m(\lambda)-\mathbb E(P_{\rm data})
 \le L_m(\lambda)-P+\frac1{n-1}+\frac{2\lambda}{n-2}.       \tag{1}
\]
This is sharper than sequential erosion for a random subface: there is no factor depending on n-m.

The common graph of the two data layers has the omitted i-sites as a vertex cover. The finite cover capacity in guard_fiber_cover_radius.md, with beta in (0,1/2] and h_m(beta)<=L_m(lambda)-1/2, gives
\[
 Q\le 1-\beta + A_J/c,\qquad
 h_m(q)=q-\frac{mq^2-q}{4(m-1)},\quad c=h_m'(\beta)>0.      \tag{2}
\]
No choice of maximum cover or approximate graph is required. In particular
\[
 \mathbb E(Q-(1-\beta))_+\le A/c,\qquad
 \mathbb E Q^2\le (1-\beta)g+A/c.                           \tag{3}
\]
The second follows by multiplying (2) by Q in [0,1].

## Exact random-subface Fourier consequence

Use uniform Walsh coefficients of the row f. Averaging over free bits kills the characters whose support meets J; the exact moment is
\[
 \mathbb E Q^2=\sum_{S\subseteq[r]}\frac{\binom{r-|S|}{m}}{\binom rm}\widehat f(S)^2.
\]
The multiplier is at least 1-m|S|/r, by a union bound (also true if this lower bound is negative). Parseval says the total squared mass is g. Consequently for any d>=0,
\[
 \sum_{|S|>d}\widehat f(S)^2
 \ge \beta g-A/c-\frac{md}{r}g.                            \tag{4}
\]
Indeed the difference g-E Q^2 is at most the tail plus md/r times the low-degree mass. Another consequence is I(f)/r >= 4(\beta g-A/c)/m, where I(f)=sum_j Pr(f(x)!=f(x^j))=4 sum_S |S| hat f(S)^2. This follows by applying the same union bound to all levels.

Suppose L(lambda)=1/2+delta>1/2, and fix gamma in (0,delta). For all sufficiently large m choose beta=2-2 sqrt(1-gamma), as in the cover radius note. Along any normalized priced-near-maximizing sequence, (1) makes A tend to zero for every m tending to infinity, even arbitrarily slowly. For every d=o(n), choose m tending to infinity sufficiently slowly that md/r tends to zero. Then uniformly in the marked direction
\[
 \sum_{|S|>d}\widehat f(S)^2\ge \beta g-o(1).                \tag{5}
\]
More quantitatively, if g>=g0>0, choose a fixed sufficiently large m so that limsup A/c < beta*g0/4. Then for all large n and d<= beta*r/(4m), (4) gives a tail >= beta*g0/2. In particular I(f)/r has a positive lower bound depending on gamma,g0,lambda and the finite convergence scale m. This is a genuine linear-scale spectral obstruction to each selected dense row, not just a bound averaged over directions. In an exact priced optimizer every row has g>=1/2 by parity replacement, so the conclusion is uniform over *all* rows. The nonlinear parity-sensitive capacity can replace the quadratic tangent in these limits, with a uniform o_m(1) error.

## Low-influence predictors and transverse resampling

Let Z:{0,1}^r->[0,1] be any test. Let X be uniform, choose J independently, and Y obtained by uniformly resampling the bits in J. Conditionally on J and the fixed bits, X,Y are iid. Thus
\[
 \mathbb E f(X)Z(X)-\mathbb E Q Z(X)
 =\tfrac12\mathbb E[(f(X)-f(Y))(Z(X)-Z(Y))].
\]
With Dirichlet energy E_Z=sum_j E[(Z(X)-Z(X^j))^2], Walsh orthogonality and the union bound give
\[
 \mathbb E(Z(X)-Z(Y))^2
 =2\sum_S[1-\Pr(J\cap S=\varnothing)]\widehat Z(S)^2
 \le \frac{m}{2r}E_Z.
\]
Therefore by Cauchy-Schwarz and (2),
\[
 \mathbb E[fZ]\le (1-\beta)\mathbb E Z + A/c
                         +\sqrt{m E_Z/(8r)}.               \tag{6}
\]
For Boolean Z the last term improves to m I(Z)/(4r), because |Z(X)-Z(Y)|=(Z(X)-Z(Y))^2 and |f(X)-f(Y)|<=1. Writing e=Pr(f!=Z), TP=E fZ and FP=E Z-TP, one has
\[
 \beta g-(1-\beta)e\le TP-(1-\beta)\mathbb E Z,
\]
since the difference between right and left is (1-2beta)FN>=0. Hence
\[
 (1-\beta)e\ge \beta g-A/c-\frac{m I(Z)}{4r}.                \tag{7}
\]
For any sequence with I(Z)=o(n), select m tending to infinity sufficiently slowly, giving e>= beta*g/(1-beta)-o(1). The bound applies to *every* Boolean function of sublinear average sensitivity, including functions with no small decision tree, and to randomized mixtures with mean sublinear sensitivity by averaging (7). Likewise (6) handles arbitrary real bounded tests with E_Z=o(n), including low Walsh degree and quantum measurement probabilities. No claim about arbitrary postprocessing of real polynomials is needed. The explicit linear influence lower bound on an approximation of sufficiently small error follows from (7) with fixed m; the scale depends on convergence of L_m.

The conclusion is necessary under hypothetical positive priced surplus; it does not construct a low-vacancy endpoint or bound high-influence row patterns. CofinalSparseWitnesses remains unresolved.

## Replay

Companion JS exhausts all Q3 square-free graphs and all 16 Boolean predictors for each marked Q3 row. It samples 48 deterministic greedy graphs each in Q4 and Q5, and sixteen predictors (including the actual row and constants) per marked row there. For every m>=2 it checks all m-subsets and fixed assignments, direct layer counts against the full data-facet average, the exact Walsh conditional second moment, the cap (2)-(3) using L=3/4 as a valid upper bound rather than asserting this is the exact priced maximum, and the covariance, resampling and prediction inequalities at three prices. The test beta=1/5 satisfies the tangent hypothesis for all tested dimensions. All counts are exact integers; price comparisons use BigInt rational arithmetic. The nonlinear refinement and asymptotic conclusions are written proofs, not replayed all-dimensional statements.


## Unpriced refinement: every linear-size transverse pool must carry influence (written only)

For the unpriced extremal problem one can localize the new capacity to an arbitrarily selected large pool of transverse coordinates. Write P_d=L_d(0), p_*=lim P_d, and suppose hypothetically p_*>1/2. Let H_n be any square-free sequence with p_n->p_*. Fix a marked direction i_n with row mean g_n>=g0>0. Choose any pool S of k transverse axes not containing i, with k>=theta*n for a fixed theta>0. Instead of sampling J from all transverse directions, sample the m free directions uniformly from S, 2<=m<=k, and freeze all other transverse bits uniformly. The two resulting data layers again give the same finite cover-capacity posterior cap (2).

The average data density is exactly the directional mean p_S=(sum_{j in S}p_j)/k. The complement T, of size ell=n-k>=1, has directional mean <=P_ell by averaging actual T-faces (set P_1=1). Thus its deficit obeys the exact bound
\[
 A=P_m-p_S
 \le P_m-p_*+\frac{n(p_*-p_n)}{k}
             +\frac{\ell(P_\ell-p_*)}{k}.                   \tag{8}
\]
The two final terms tend uniformly to zero when k>=theta*n: for the last term split ell at a fixed large cutoff R, use ell/k<=R/(theta*n) for the small case and P_ell-p_*<=P_R-p_* in the large case, then let R increase. This uses unpriced linear edge accounting and does not assert the analogous claim for positive prices, whose cross-pool vacancy term is not additive.

All the resampling formulas above apply with the multiplier binom(k-|U intersect S|,m)/binom(k,m) for the full Walsh character U, and with E_Z and I(Z) summed only over j in S. In particular
\[
 \sum_{|U\cap S|>d}\widehat f(U)^2
 \ge \beta g_n-A/c-\frac{md}{k}g_n,\qquad
 \frac{1}{k}\sum_{j\in S} I_j(f)\ge\frac4m(\beta g_n-A/c).  \tag{9}
\]
For any fixed gamma<p_*-1/2 choose beta as before and take a fixed sufficiently large m with (P_m-p_*)/c<beta*g0/4; then the right-hand side of the influence inequality is bounded below by 2*beta*g0/m for all sufficiently large n, uniformly in i and S. For d<=beta*k/(4m), the spectral tail is at least beta*g0/2. For Boolean predictors Z, equation (7) similarly holds with the restricted influence divided by k. If their restricted mean influence tends to zero, take m tending slowly to infinity to recover the same positive error bound beta*g_n/(1-beta)-o(1).

Consequently, for each fixed theta and g0 there is a positive threshold tau (depending on the finite convergence scale P_m-p_*) such that fewer than theta*n transverse coordinates of ANY selected row of mean at least g0 can have I_j(f)<tau along this unpriced extremizing sequence. Otherwise choose a pool of ceil(theta*n) such coordinates, contradicting (9). Exact unpriced optimizers have g_n>=1/2 for every row by parity replacement. Thus any hypothetical unpriced superhalf optimum forces each of its dense rows to remain genuinely sensitive throughout every positive-fraction pool of axes, even when the pool is chosen adversarially for that row. This is stronger than a lower bound on total influence alone: dependence cannot be concentrated in a proper fixed-fraction set with asymptotically negligible sensitivity elsewhere.

This additional localization is written mathematics only, not part of replay 48664965703 or a Lean certificate. The unrestricted density is still open; high-influence patterns are not excluded.
