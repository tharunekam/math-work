# Shared quadratic moments at the uniform-price escape weighting

The rational weights in vertex order core 0 through 7, then outer 0 through 7, have numerators
`[5,15,201,15,15,98,201,15,35,35,30,128,221,216,5,5]` over 1240.
The shared-moment relaxation replaces every product of two weights by a symmetric moment entry Mᵢⱼ and enforces M·1=w. This experiment concerns the strength of that relaxation for this Vega weighting. The global H1 theorem remains open.

## Exact feasible linear pseudo-model

The JSON witness gives all 136 independent entries of M as integers over 62000. The checker reconstructs the literal graph, the 30 maximal independent sets and all 78,660 feasible directed mask/pivot pairs. It verifies 16 exact row equalities and 985 structural inequalities, including scaled independent-set, core and balance rows, upper cap products, diagonal tangents, nonnegativity and strict density. The least lifted one-sided energy is 2610/62000 > 1/25. The least lifted paired energy is 5336/62000 > 2/25. Both have explicit attaining masks in the witness. This is a pseudo-model for the linear relaxation. Its quadratic form at e₀−e₁ equals −11/62000.

## Exact exclusion after imposing positive semidefiniteness

For positive semidefinite M with M·1=w and total weight one, C=M−wwᵀ is positive semidefinite. For any vector v with t=v·w, the identity vᵀCv=(v−t1)ᵀM(v−t1) proves this claim. Each integer direction v supplies the valid upper inequality −vᵀMv ≤ −(v·w)².

For a feasible mask I, pivot j and K=I∩N(j), the lifted one-sided energy is
2∑_{{u,v}∈E(I)} M_uv + w(K) − 2∑_{u∈K}∑_{v∈I} M_uv.
A paired row adds the complementary mask using the same pivot. The certificates use the weak no-sparse inequalities (energies at least 1/25 or 2/25). Excluding even that closure excludes every strict no-sparse pseudo-model.

The BigInt checker reconstructs the inequalities, validates each independent set and mask guard, checks all inequality multipliers are nonnegative, and sums the weighted columns. The 136 moment columns all cancel. At the anchor the residual right-hand side is strictly negative, contradicting the combined inequality. The first certificate uses 55 one-sided masks and 33 centered positive-semidefinite directions. Eleven of its mask guards meet an endpoint.

The second certificate uses only masks whose two feasibility inequalities each have slack at least 5/1240, with 52 one-sided rows and one paired row. The other rows are 39 centered positive-semidefinite directions, 18 scaled independent sets, nine nonnegativity bounds, one core row, one balance row and 16 marginal equalities. No numerical solver participates in either verification.

## Lifting the second certificate to neighboring weightings

Write w₀=a/D with D=1240. For each PSD direction, put t₀=v·w₀. The identity (v·w−t₀)²≥0 gives
−(v·w)²≤t₀²−2t₀(v·w).
The resulting tangent-majorized right-hand side is affine in w. The checker returns integers C and G describing its positive D² multiple as C+G·w and verifies the exact negativity H=D C+G·a<0.

If normalized weights differ by δ with total zero, then |G·δ|≤(max G−min G)‖δ‖₁/2 and |δ(I)|≤‖δ‖₁/2 for every set I. Thus the affine contradiction persists whenever
‖δ‖₁ < −2H/[D(max G−min G)],
and every guard persists whenever ‖δ‖₁≤10/1240. The smaller exact radius in the receipt exceeds 1/32000. In particular, every admissible weighting with ‖w−w₀‖₁≤1/32000 is excluded by the PSD relaxation with the listed guarded mask rows.

## Replaying

Run `node verify_fixed_moment.js fixed_moment_model.json` and `node verify_psd_exclusion.js certificate.json`. The same second verifier supports both Farkas certificates. The SciPy scripts were used only to propose weights and multipliers. Optional reproduction of the strict-guard dual search uses `OPENBLAS_NUM_THREADS=1 python fixed_moment_psd.py 5` beside `fixed_shared_moment.py`.
