# Upper-order permanent comparison ledgers

All 31 entrypoints in the manifest ran against their recorded source bytes using the published 4096-site profile. The packet contains the complete program sources, input files, full stdout and SHA-256 of each stdout. Run `python3 replay.py` with Node on PATH, or append exact entrypoint names from the manifest. The recorded execution used V8 with a restricted CommonJS/CLI wrapper, printed the normal entrypoint output and included no substitution in the scalar programs. The Node launcher is supplied for native reproduction. The only generated extra input is `forward-109.json`, which converts the independently regenerated integer permanents from packet a943a08f1d8ca90d5c95f1d34921ee72ff4ad067 to the two fields read by the older natural Newton verifier.

## Dimension and displacement joins

Write q=∑(f(d)−d)²/n². A nonidentity has q≥2/n². The following channels suffice; their numerical lower values and upper thresholds are the ones emitted by the present sources. For q=0 the matrices agree.

| Orders | Small displacement | Middle displacement and selected actual comparison | Larger displacement |
|---|---|---|---|
| 400–499 | 186 grouped Cauchy cells from .000004 to .015; log margin .0349476 | .015–.150, lower 1.1996608 against 1.195675709 | From .149, mixed endpoint capacity |
| 500–549 | 210 cells from .000004 to .020; log margin .1268766 | .020–.171, lower 1.2001903 against 1.194739570 | From .171, finite capacity ladder |
| 550–699 | 160 cells from .000004 to .011; log margin .0116485 | .011–.018, 1.1948247 against 1.194415108; .018–.171, 1.1971062 against 1.195837082 | From .169, finite capacity ladder |
| 700–1500 | q≤.020, switched-minor comparison 1.1071559 adverse against 1.1388772 gain | .020–.171, 1.1954770 against 1.195157 | From .171, order-700 capacity ladder |
| 1501–3000 | q≤.065, the 1400–3000 small entry gives adverse 1.1083789 against gain 1.1317659 | .065–.20, 135 Fourier cells give 1.2171372 against 1.210013 | The order-700 capacity ladder already applies from .171 |
| 3000–10000 | q≤.24, adverse 1.0598506 versus endpoint scale squared at least 1.058² | | From .24, uniform capacity |
| 10000–425000 | q≤.24, adverse .964733 versus scale squared at least 1.06² | | From .24, uniform capacity |
| n≥425000 | q<6, five-minor recursion bounds adverse coefficient below .0403, versus the available 11/256 surplus | | q≥6, ordinary capacity plus the natural permanent bound |

The natural paired Newton, finite site scales/Grams, and additional overlapping dimension and displacement ledgers are in the same manifest. Several values printed in the historical cutoff notes are higher than the current stock-replay minimum. The 700 middle paper quotes 1.1960647 and the source gives 1.1954770; both exceed its actual threshold. The table uses the weaker, reproduced values at the 400, 500, 550 and 700 transitions. The largest omitted low-q endpoint .000004 in the first three rows is below 2/699².

## Analytic dependencies

A raw scalar pass evaluates the inequalities supplied to each ledger. The general-$n$ statement further needs the finite matching/positive-cofactor identities, symmetric scaling, bilinear rearrangement and its capacity surplus, the stochastic permanent lower bound, and the moving-cofactor and signed diagram estimates. In the degree expansions a signed operator and the compression of an absolute Fourier multiplier can have different norms. The high-order comparisons use the unconditioned majorant here. In particular for circulant absolute-symbol coefficients t with ∑|t_d|²≤2L and bᵢ=aᵢvᵢ, grouping pairs by their displacement and Cauchy–Schwarz give
`‖diag(b/n) T diag(b/n)‖F² ≤ 2(q/n) mean(a⁴) max(v)⁴`.
The projected version cannot be larger. A row of a *full* symmetric circulant and the corresponding row of its spectral absolute have equal squared norm because their squares agree. Subsequent compression can decrease the unweighted row norm. These identities do not identify the actual conditioned Frobenius norm of a signed compressed matrix with the positive one. Orders 100–399 use either the tensor-specific positive upper at 100 or the unconditioned sum-of-squares majorant under the name `change`; their full entrypoint outputs are being recorded separately.

The signed low-degree expansion can delete a suppressed nonloop core link by summing its entire path when both endpoint degrees are ≥3. A single surviving core vertex requires deleting a returning path when its even degree is ≥4. Each deletion reduces excess by one; the resulting minimum-degree-two components retain nonempty cycles, each of length at least two in the original bipartite graph. The norm controls refer to the actual sign pattern until the path has been contracted. For signed high degrees, a common positive marginal covariance dominates both signs and supplies the phase-integrated moment bound. For the small-q branches the cofactor switching recurrence and its primitive-weighted spatial error still require their symbolic proofs. The packet is an arithmetic and source audit; it contains no proof-assistant verdict for the original theorem.
