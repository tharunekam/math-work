# Directional density from local sensitivity

Let `S` consist of `m` directions of a square-free Boolean cube graph. Its edge indicators satisfy `f_i(x)=f_i(x⊕e_i)`. Write `D(x)=Σ_{i∈S} f_i(x)`, `p=E D/m`, and `s_i(x)=#{j∈S\{i}: f_i(x)≠f_i(x⊕e_j)}`. All expectations use uniform vertices. Coordinates outside `S` may be fixed in every argument and then averaged.

## A clipped wedge inequality

At `x`, each unordered pair of retained directions `i,j` must lose the `i`-edge at `x⊕e_j` or the `j`-edge at `x⊕e_i`. Charge that pair to one losing row. A retained row receives at most `min(s_i,D−1)` charges. For `0<α≤1`, this gives the pointwise bound

\[
D(D-1)_+^{\alpha}\le 2\sum_{i\in S}f_i(x)s_i(x)^{\alpha}.
\]

When `D≥2`, use `min(s,D−1) ≤ s^α(D−1)^(1−α)`. For `D≤1` the left side vanishes. Convexity of `u↦(u−1)_+^(1+α)` gives

\[
p\le \frac1m+\frac1m\left(2\sum_{i\in S}\mathbb E s_i^{\alpha}\right)^{1/(1+\alpha)}.
\]

At `α=1`, flipping the partner coordinate pairs the two sides of each sensitivity event. Consequently `E(f_i s_i)=E s_i/2` and `E D(D−1)≤Σ_i E s_i`. The constant in this last inequality is sharp on a square with three retained sides. For each actual square with axes in `S`, summing over its four corners gives exactly four units of slack for one retained side, six units for an adjacent pair of retained sides and zero in every other square-free case. This yields an independent check on the normalization.

## Real polynomial threshold rows

On the `m−1` partner bits of a given row, suppose its sign is represented by a real polynomial of degree `d_i`. Freeze the other bits and multilinearize. For `m≥2`, OpenAI's bound on average sensitivity gives `E s_i≤8d_i√(m−1)`. Degree zero contributes zero. Writing `d̄=Σ_i d_i/m`, Jensen's inequality gives

\[
p\le\frac{1+\sqrt{1+32m\bar d\sqrt{m-1}}}{2m}.
\]

Thus mean degree `o(√m)` forces vanishing density. The comparator repository names `OAI.Combinatorics.GotsmanLinial.Main` as its solution module and `OAI.LeanBlast.GotsmanLinial.gotsmanLinialStatement` as the theorem. That repository pins Lean 4.34.1. This citation supplies a mathematical input to the estimate. A native import in the W58 4.33.1 environment requires a port. [Statement and solution manifest](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/ComparatorChallenges/GotsmanLinial.json) · [Paper](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026)

For fixed `d`, the clipped inequality improves this exponent. Chang, Slote, Tseng, Volberg and Zhang prove `E√s_i ≤ C_d(log(e m))^{C_d}` for each degree-`d` threshold row. Taking `α=1/2` gives

\[
p\le \frac1m+(2C_d)^{2/3}m^{-1/3}(\log(em))^{2C_d/3}.
\]

There are degree-two examples with density of order `m^(−1/2)`. Retain precisely the edges between a central Hamming layer and the next layer. Its row tests `−(sum of the partner bits − k)^2≥0`, using bits in `{0,1}`. Every square spans two distinct successive layer transitions. [Boolean surface area, v3](https://arxiv.org/abs/2604.08095v3)

The elementary recursion is consistent with these inputs. For a sign polynomial `F`, choose `g_i=sign(∂_i P)` on the partner signs, assigning sign `+1` at zero. Under ±1-valued output, `Inf_i F=E[F X_i g_i]`. Cauchy–Schwarz bounds `AS(F)^2` by `E(Σ X_i g_i)^2`. For `i≠j`, conditioning on all other signs makes a cross term `(∂_j g_i)(∂_i g_j)`. Its absolute value is at most half the sum of the absolute derivatives. Summing bounds the cross terms by `Σ AS(g_i)`, proving `AS_d(k)≤sqrt(k+k AS_{d−1}(k−1))`, with `AS_0=0`. Unate rows of arbitrary threshold degree also satisfy `AS≤√k`, since their derivative signs can all be chosen constant. Their density is `O(m^(−1/4))`.

## Halfspaces without a logarithmic loss

For an affine threshold row, let `a_i` be the kth largest absolute coefficient among the `m−1` partner bits, where `1≤k≤m−1`. At an active vertex, call the row robust if its score is at least `2a_i`, including equality. Such a row can turn off only in a coordinate of coefficient magnitude strictly exceeding `a_i`. Each robust row has at most `k−1` such coordinates. Charging among robust rows therefore bounds their count by `2k−1` at every vertex.

If `a_i>0`, freeze all but the `k` largest coefficients and reverse signs to make those coefficients positive. Two comparable but distinct subsets give scores differing by at least `2a_i`. The event `0≤score<2a_i` is an antichain, with probability at most `2^(−k) binom(k,⌊k/2⌋)` by Sperner's theorem. If `a_i=0`, this event is empty. Therefore

\[
p\le\frac{2k-1}{m}+2^{-k}\binom{k}{\lfloor k/2\rfloor}.
\]

Taking `k` of order `m^(2/3)` gives `O(m^(−1/3))` with no external sensitivity theorem. If each row has at least `k` coefficients tied for largest absolute magnitude, a robust row has no losing partner at all, so at most one robust row is present. In that case `p≤1/m+2^(−k)binom(k,⌊k/2⌋)`, giving `O(m^(−1/2))` when `k` is proportional to `m`.

## A density-sensitive bound for unate rows

For unate rows, including all affine halfspaces, the sensitivity identity keeps a factor of the retained density. Choose a uniform row `I∈S` independently of the cube vertex and let `A={f_I(X)=1}`. Let `σ_{ij}∈{−1,1}` be the monotonicity sign of row `i` in coordinate `j` and put `Z=Σ_{j∈S\{I}}σ_{Ij}X_j`. The signs may depend on `I` and the frozen outside coordinates. Conditional on those quantities, `Z` has exactly the law of a sum of `m−1` independent uniform signs. Since `E Z=0`, averaging the identity for signed row output `2f_i−1` gives `m⁻¹Σ_i E s_i=2 E[1_A Z]`. For `p>0` and `λ>0`, Jensen's inequality conditioned on `A` gives

\[
\mathbb E[Z\mid A]\le\{(m-1)\lambda^2/2+\log(1/p)\}/\lambda.
\]

Combining the optimized right side with `E D(D−1)≥m²p²−mp` gives

\[
mp-1\le2\sqrt{2(m-1)\log(1/p)},\qquad
p\le \frac{1+2\sqrt{2(m-1)\log m}}{m}.
\]

For the last bound one can assume `p>1/m`. The exact binomial distribution improves the finite constants. For every real `t`, the same proof gives `mp²−p≤2pt+2 E[(Z−t)_+]`, with the final expectation an explicit `m`-term binomial sum.

A further class permits derivative signs that vary with the partner bits. Suppose each row has signs `g_{ij}∈{−1,1}` independent of `X_j`, agreeing with its discrete derivative sign wherever the derivative is nonzero, and each `g_{ij}` has real Fourier degree at most `r` on the frozen slice. Then `Z_i=Σ_j X_j g_{ij}` has degree at most `r+1`. The cross-term calculation above and `AS(g_{ij})≤r` give `E Z_i²≤(m−1)(r+1)`. The last inequality follows from Parseval, since each nonzero Fourier coefficient has level at most `r` and `g_{ij}²=1`. Bonami–Beckner hypercontractivity gives `‖Z_i‖_q≤(q−1)^((r+1)/2)√((m−1)(r+1))` for `q≥2`. Apply Hölder jointly to the uniform row and vertex. With `q=max(2,log(1/p))`, `p^(−1/q)≤e`, giving

\[
mp-1\le 2e\,(q-1)^{(r+1)/2}\sqrt{(m-1)(r+1)}.
\]

In particular `p=O_r(m^(−1/2)(log(em))^((r+1)/2))`. This applies to a quadratic threshold row when each partner variable interacts in quadratic monomials with at most `r` other partner variables. Its derivative sign then depends on at most `r` signs. The earlier surface-area bound still applies when a row has unrestricted quadratic interactions. [Hypercontractivity for low-degree cube polynomials, Theorem 9.21](https://www.cs.cmu.edu/~odonnell/analysis-of-boolean-functions/)

## Logarithmic average degree for affine threshold rows

The top-coefficient argument yields a stronger bound when the near-margin term is measured relative to the retained mass. For each row condition on all coordinates except the `k` largest coefficients and orient those signs in the increasing direction. Let `A={score≥0}` and `B={0≤score<2a_i}`. If `a_i>0`, changing a negative top sign to positive sends every point of `B` into `A\B`. Write `T_k=P[Bin(k,1/2)<k/4]`. At most a fraction `T_k` of the entire top-sign cube has fewer than `k/4` negative coordinates. Counting directed edges from `B` to `A\B` gives

\[
k\bigl(\Pr(A)-\Pr(B)\bigr)\ge (k/4)\bigl(\Pr(B)-T_k\bigr).
\]

Every destination receives at most `k` edges. Rearranging yields `5 Pr(B)≤4 Pr(A)+T_k`. If `a_i=0`, `B` is empty so the same conclusion holds. Averaging over the frozen bits and over rows preserves the bound. Robust active rows, the points in `A\B`, number at most `2k−1` at every vertex by the directed pair count above. Hence, for each `1≤k≤m−1`,

\[
        p\le 5(2k-1)/m+T_k\le 5(2k-1)/m+e^{-k/8}.
\]

The second bound is Hoeffding's inequality for `k` independent fair bits. For all sufficiently large `m`, take `k=⌈8 log m⌉`, giving `mp≤80 log m+6`. The level-balanced binary decision-tree family of conjunction rows gives average degree of order `log m`, so the growth rate for all halfspace rows is sharp. A row in that construction tests agreement with the assignment on its ancestors, which is a single affine threshold. The finite constant here is an upper bound only.
