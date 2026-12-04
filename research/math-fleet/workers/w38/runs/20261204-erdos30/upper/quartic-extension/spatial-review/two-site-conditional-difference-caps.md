# Every two-site Boolean conditioning preserves the ordinary difference cap

Consider the moments `L` in `degree-four-spatial-completion.md`, SHA256 `f3391a9f72be087b6a75c84dc064dab79e331b980bb76cf98627c04d48c61486`, with its exact parameter sequence. Fix a positive ordinary difference `d`. Let `D` be the collection of unordered site pairs of difference `d`, and `P_d=∑_(g∈D) X_g`, where `X_{ij}=X_iX_j`. For distinct sites `i,j`, choose any Boolean assignment and let `A` be its two-site indicator. Then

`0 ≤ L[A P_d] ≤ L[A]`.

This gives all four scalar capacities after conditioning on two chosen sites. The argument concerns these individual Boolean indicators. The full matrix of the missing-difference localizer permits arbitrary linear combinations of sites and requires its own analysis.

## Two occupied sites

Write `e={i,j}`, `w_e=L[X_e]` and `R_d=∑_(g∈D)w_g`. If `e∈D`, a second edge of difference `d` forms an AP triple when it intersects `e`, or a Sidon parallelogram when it is disjoint. All corresponding moments vanish. The `g=e` term equals `w_e`, giving equality.

Suppose `e∉D`. At most four members of D intersect e and each cubic term is at most `3p³`. A disjoint forbidden union has exact moment zero. For the other unions, use the genuine fourth-moment expansion (8)–(9) from `weighted-forbidden-fourth-comparison.md`. Its leading term is `w_e w_g`. Its cross-covariance term is at most `4p² β_s`, because every off-diagonal covariance is at most `β_s` by the explicit pair formula in `variable-count-pair-law-and-fourth-tails.md`. The remaining signed terms have absolute value at most

`p⁴ [288/r² + 12/(ρKr)]`.

Two further terms cover the allowed-support repair and the spatial correction. The first has absolute value at most `3240p⁴/(N−183)` per four-set by `quartic-baseline-positivity-reduction.md`, Section 3. The second has absolute value at most `8192p² Mt/n²` per four-set by (14)–(15) of the completion. Since `|D|≤n`, `nβ_s≤9p/8`, `np²<2` and `N=n/2≥366`, the sum of all errors, including intersecting edges, is at most `p² E`, where

`E = 17p + 576/r² + 24/(ρKr) + 12960p² + 8192 Mt/n`.

Indeed the intersection and cross-covariance terms together cost `(12+9/2)p³ ≤ 17p³`. Summing the nonnegative leading products only over allowed disjoint unions costs at most `w_e R_d`. Consequently `L[X_e P_d] ≤ w_e R_d+p²E`.

The capacity estimate (19) in the weighted comparison gives `R_d=(n−d)w_d ≤ 1−tp/8`. With `w_e≥p²/2` and `tp=1/(r−1/2)>1/r` this yields

`L[X_e(1−P_d)] ≥ p² [1/(16r)−E] > p²/(32r)`.

For the last strict inequality, multiply by `r`. The constant cost is `24/(ρK)`. Each positive cost `17rp`, `576/r`, `12960rp²`, `8192rMt/n` decreases for `t≥2^80` and `r=Kt`. Direct rational arithmetic at `t=2^80`, `K=2^20`, `ρ=1/64` gives

`1/16−r E = 7770675450331816904664273146743121930058999685439992277231963224312973458126131693617143 / 127314748520905380391777855525485701437950587711899643033987475229031822114181517970243584 > 1/32`.

The lower bound `L[X_e P_d]≥0` follows since each summand is a nonnegative moment. Thus the slack for the two-occupied pattern lies in `[0,w_e]`, including the equality case `e∈D`.

## The other three assignments

The earlier cubic comparison proves `R_d≤1−14p`, `Cov_genuine(X_i,P_d)<5p²`, and a possible change of at most `200p³` from the AP repair for this difference sum. The subsequent fourth repairs preserve all of those cubic moments. Thus

`L[X_i(1−P_d)] ≥ 14p² − 5p² − 200p³ > 2p²`,

using `p≤1/256`. Subtracting the previously bounded two-occupied slack, at most `w_e≤2p²`, gives `L[X_i(1−X_j)(1−P_d)]≥0`. Interchanging i and j gives the other single-occupied pattern.

For two unoccupied sites, expand the slack. Each single-site slack is at most `p` because `L[X_i P_d]≥0`; the two-occupied slack is nonnegative. Therefore

`L[(1−X_i)(1−X_j)(1−P_d)] ≥ 1−R_d−2p ≥ 12p`.

Finally `L[A P_d]≥0` for every assignment. Each summand `L[A X_g]` is a marginal of a nonnegative Boolean distribution on the at most four involved sites. All two-site assignment probabilities themselves are strictly positive under the displayed parameters, so dividing by `L[A]` also gives the normalized conditional capacities.

The independent diagnostic `check_conditional_capacity.py` checks the scalar inequalities exactly at `j=40,41,42,50`. Monotonicity supplies the assertion for every integer `j≥40`. This extension is an ordinary proof for the stated pseudomoments.
