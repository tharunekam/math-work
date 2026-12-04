# Independent audit of the missing-difference localizer

I reviewed `missing-difference-localizer-obstruction.md` at SHA256 `009f44a1db5b5c3fb4afb28087075613e7c3921deeb881b4f3b26d5659491625`. For the explicit real spatial fourth-moment construction, the stated test satisfies `L[(1−P₂)ℓ²] < −tp²/2`. The proof uses the earlier moment estimates and the spatial repair's absolute residual bound on the balanced pair space. This conclusion is compatible with positivity on each of the four individual Boolean assignments to any pair of sites.

## Forcing the endpoints

The test wave has zero mean in every even block, with squared norm `1/t` there. It vanishes on the odd color. Given the partition and counts, its variance is the mean over even populations of `a(R)=R(m−R)/(m(m−1))`. Fixed total count cancels the linear term in its expansion around `μ`; the remaining variation is a sum of count-deviation squares. Sparsity of both transfer vectors and their amplitude bounds give the loss `5μ/(ρm(m−1)) ≤ p²` uniformly, including partitions with different offsets.

For a population with `s≤2` forced endpoints, the residual sampling coefficient is `(R−s)(m−R)/((m−s)(m−s−1))`. Its possible decrease from `a(R)` is bounded by `2s/m`. Removing endpoints and re-centering the wave costs at most `4s/n+4s²/[n(m−s)]` in squared norm because every entry has magnitude at most `2/√n`. Over all affected populations, `∑s=2`. The initial squared norm per population is at most `1/t`, and the sampling coefficient is at most one. Thus `8/n+24/n` is a valid total loss. The lower variance bound is pointwise in partition and counts, which justifies multiplying it by the actual conditional inclusion probability before averaging. Any induced conditional mean of the wave has nonnegative square.

## Perturbations and the signed bilinear form

For each lag-two edge there are at most three AP completions and at most six incident pairs from those completions. Weights in `ℓ²` cost at most `4/n` per site product, with a factor two on off-diagonal terms. The sparse and dense cubic corrections fit inside `4096p³`. The forbidden fourth edit costs at most `336np⁴`, and the allowed fourth-margin edit costs at most `7000np⁴`. These give the pre-spatial upper bound in (6).

The homogeneous color-triple margins imply `G(η)Vᵀ=0` for the color-specific incidence map V. For a fixed pair and a same-site incidence row, every intersecting term is zero and the disjoint sum is exactly a homogeneous color margin. Therefore both test arguments D and Cpair may be projected to H.

For any bounded color-balanced spatial vector `v`, the degree of its edge product is zero toward the other color and `−v_i²` toward its own color. The clique-incidence Gram bound gives a projection residual of norm at most two. The periodic lag-two correlation is at least `cos(4πM/N)∥v∥²`, and deleting the two wraparound edges costs at most two. This proves the positive lower bound `q_v(P_H D)≥n/10`. The identity for `q_v(Cpair)` gives the lower bounds `−3` after projection for all frame vectors and `n/33` for the two polarized vectors associated with the test cosine and any other retained mode. The test cosine is the chosen real cosine basis element of the even parity circle at `k=t`, which has block-transfer eigenvalue zero.

The mass of the other retained eigenvalues exceeds `15t/8` using the reciprocal-square frequency tail. Counting both polarization signs and the outer bilinear factor two gives the coefficient `512/330`. For the non-rank terms, the absolute operator residual on H is at most `2Λ+S+(7n+61440)S≤11nS`. The term `S` includes the nonnegative diagonal contribution, whose bilinear form can have either sign. Multiplying by `2∥P_HD∥∥P_HCpair∥≤2√n` gives `22n^(3/2)S`. Thus the spatial increase exceeds `11tp²/4`, while the pre-spatial value is below `9tp²/4`. The localizer is strictly negative with the stated margin.

## Degree-six consequence

In the Boolean and Sidon equality ideal, `P₂²−P₂` reduces to zero. The individual diagonal terms are Boolean reductions. The cross terms are either AP triples or four-site parallelograms. Multiplying this relation by `ℓ²` requires moment constraints through degree six. Any degree-six positive extension which enforces those equality constraints against their permitted degree-six monomial multipliers would give `L[((1−P₂)ℓ)²]=L[(1−P₂)ℓ²]≥0`, a contradiction. This scope should be specified whenever the extension obstruction is reported. It does not follow from merely imposing scalar zeros for forbidden four-sets together with a higher-order Gram matrix.

`check_localizer.py` independently verifies 1,500 forced-count coefficient inequalities, the square identity on all 463 Sidon subsets of a 12-site interval, and exact rational budgets for `j=40,41,42,50`. Exact stdout and exit status are in `localizer-independent-receipt.json`. The mathematical proof of the operator estimates supplies their uniform scope.
