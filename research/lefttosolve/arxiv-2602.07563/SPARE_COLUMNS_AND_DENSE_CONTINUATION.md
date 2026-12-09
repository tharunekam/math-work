# Worker checkpoint: extending the physical bounds

The parent all-board unit-disk problem is IN_PROGRESS. Research PR192 merged at acfca33a58377a658252640ea517002bbf677656. This checkpoint records a proved variance refinement and the remaining dense saddle obligations.

## Spare rows or columns

Root reviewed OPTIMAL_CONE_SPARE_COLUMNS_REFINEMENT.md (289755b0caea56ece3ccbff02c6f40fd35903559), including the exact competitor inequalities after the unused-column shift. For an oriented n-column board, replacing one selected edge by a free-column edge forces each such coordinate to exceed its selected row weight. Translation on those disjoint coordinates removes (n-k) times the selected sum from their exponential potential. Each shifted edge used by a rival belongs to a different selected row whose original edge the rival omitted: J is a subset of I. The residual coefficient of every selected variable is therefore either zero or one. Positivity, monotonicity, and log-concavity of the residual marginal follow as in the reviewed PR192 optimal-cone proof; no probability of competing assignments is counted twice.

Consequently with b=1+max(m,n)-k the finite physical law satisfies Var_x(C)<=E_x C/(b-x)<=k/(b-x)^2 for x<b, and its centered characteristic function is nonzero for |Im z|<sqrt(2/k)(b-Re z) there. This sharpens the base rate 1 at positive long-side surplus. The 3-by-3 example with k=2 correctly shows why simultaneously making unit row and column shifts does not prove the same residual monotonicity: the resulting coefficient difference can be a_2-a_1. Verdict: PASS as ordinary mathematics, no Lean or official verdict.

## What remains for the dense outer integral

DENSE_VARIABLE_CUTOFF_EQUATIONS.md (73831feb416079419d8001a580fac1e81edbd6f3) records a candidate family of cutoffs, not a completed physical nonvanishing theorem. Root checked its differentiated equations for P, d and J, including the endpoint P(1/2)=lambda/2 and the v=0 specialization. The stationary envelope derivative is conditional on existence and regularity of the family. Values labelled numerical diagnostics have not been promoted to interval certificates.

The live dense subtask is testing a scaled contour T=z T* and inner path z t*(x) instead. A full result requires rigorous global tail suppression, control of the empirical correction over the entire relevant scale range, and nonvanishing of the joint scalar/bridge saddle with the true physical integral. A single conditional value, numerical descent samples, or analyticity of the limiting pressure do not suffice. No change to the parent solution or publication status follows.
