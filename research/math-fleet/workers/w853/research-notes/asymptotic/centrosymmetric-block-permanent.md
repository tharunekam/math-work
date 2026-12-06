# A finite family of lower bounds for centrosymmetric permanents

Let S be a doubly stochastic matrix of order n ≥ 2, preserved by reversing rows and columns together. From each reflected pair of columns choose one for a plus block and one for a minus block. Give these columns scores +1 and −1, respectively. In odd dimension give the middle column score 0. Write χ for the score vector, m = floor(n/2) and a_i = (Sχ)_i for i = 1,…,m. Put A² = Σ a_i² in even dimension, and A² = Σ a_i² − max a_i² in odd dimension. All blocks and all choices of signs are allowed. Set

    F_j = 4^j binom(2m−2j,m−j)/binom(2m,m),
    D_j = F_j/(2m−2j−1),             0 ≤ j < m.

Then for every j in this range,

    per(S) / (n!/n^n) ≥ F_j − j D_j + [D_j/(1+D_j)] A².       (1)

In particular j=0 gives 1 + A²/(2m). Each j supplies a supporting line, so one can take their maximum. The result concerns matrices after exact doubly stochastic scaling. Lower bounds on A² may be substituted since D_j is positive.

## Extract the coefficient for the two blocks

Write p(x) = ∏_i (Sx)_i. Apply the stable homogeneous capacity inequality in degree d: a homogeneous real stable polynomial in d variables with nonnegative coefficients has squarefree full coefficient at least (d!/d^d) inf_{x>0} p(x)/∏x. This is the Gurvits capacity form of the van der Waerden inequality. For the left and right blocks each of cardinality m, let T(x) be the sum of monomials of p of degree m in each block, and in odd dimension also degree exactly 1 in the middle variable. With c_m=m!/m^m,

    per(S) ≥ c_m² inf_{x>0} T(x)/∏x.                          (2)

For clarity, the block projection T need not be asserted jointly stable. In odd dimension extract the single middle coefficient first by differentiation and specialization at zero, which preserves stability. For fixed positive right variables y, homogenize the left section of the remaining polynomial by multiplying all right coordinates by the same indeterminate t. The resulting polynomial in (left variables,t) is stable, since the right coordinates t y_j all have positive imaginary part in the upper half-plane. Extract [t^m] by differentiation and specialization. This gives a homogeneous stable left polynomial of degree m. Apply the coefficient bound to it. The resulting left squarefree coefficient as a polynomial in the right variables is stable, since it is also the mixed derivative of the original polynomial specialized at zero in the left variables, and homogeneous of degree m. Applying the bound again gives (2). Zero polynomials follow by limits. The odd middle variable is restored as a homogeneous factor of degree one.

The quotient T(exp u)/exp(Σu_j) is convex in u, being a positive sum of exponentials of linear functions. It is invariant under reversal, which exchanges the two equal-degree blocks. Averaging u with its reversal therefore permits restriction of the infimum in (2) to symmetric x. In odd dimension the central scale can be set freely since the degree there is one.

## Symmetric scaled probabilities and their cost

First take S positive. For symmetric x, define P_ij = S_ij x_j/(Sx)_i. It is row stochastic and centrosymmetric. Independently sample one column per row using P. Then T(x)/∏x equals exp(K) times the probability of the required block totals, with

    K = Σ_i KL(S_i || P_i) = log(∏(Sx)_i / ∏x_j).

The identity uses the row and column sums of S. Let b_i = (Pχ)_i. Pinsker's inequality gives KL(S_i || P_i) ≥ (a_i−b_i)²/2, since the score has absolute value ≤1. Reversal pairs the contributions, giving K ≥ Σ_{i=1}^m (a_i−b_i)². These estimates compare the original S and the local matrix P for every choice of symmetric scales.

In even dimension each pair of independent row choices has opposite mean scores ±b_i. The probability of exactly m choices from the plus block is

    (1/(2π)) ∫_{−π}^π ∏_i [cos²(θ/2) + b_i² sin²(θ/2)] dθ.

This is the constant Fourier coefficient of the centered selection count. Let B_m=binom(2m,m)/4^m be the value with all b_i zero.

In odd dimension set the middle scale so the expected number of middle-column choices equals one. For positive S this expectation increases continuously from 0 to n. If the corresponding row probabilities are u_i, their generating polynomial h(z)=∏(1−u_i+u_i z) has capacity inf h(z)/z = h(1) = 1, by log convexity in log z and Σu_i=1. The univariate real-rooted capacity derivative inequality gives [z]h ≥ ((n−1)/n)^(n−1). One direct proof for positive u_i sets s=h'(0)/h(0). Arithmetic-geometric mean bounds h(z) ≤ h(0)(1+sz/n)^n, and substitution z=n/((n−1)s) gives the derivative inequality.

Condition on which single row chose the middle column. The other rows are independent conditional on avoiding that column. If the central row was selected, the remaining pairs have conditional opposite mean scores b_i/(1−u_i). If a noncentral row was selected, there are m−1 such pairs and two unpaired rows. The central row is fair and the other row can have arbitrary conditional bias. In the integral their product has real part cos²(θ/2). Its imaginary part is odd and integrates to zero against the real, even factors from surviving pairs. Thus this pair contributes exactly the zero-bias factor. Conditional probabilities of balanced left/right counts are bounded below by the same integral using the unconditioned b_i for surviving pairs, setting an omitted pair's b to zero. This follows from monotonicity in each squared bias.

## Exact lower envelope of the integral

For 0≤v_i≤1 with t=Σv_i, fix θ and write c=cos²(θ/2), s=sin²(θ/2). For fixed sum v_i+v_j, (c+s v_i)(c+s v_j) is smallest when v_i v_j is smallest. Moving two fractional coordinates apart until one is 0 or 1 never increases the integral. Therefore the integral divided by B_m is at least the piecewise linear interpolation G_m(t) joining F_j at integer j. In fact this is the exact minimum at fixed t. With j ones the integral is B_(m−j), and the single possible fractional coordinate interpolates between adjacent values. Their differences are D_j = F_(j+1)−F_j = F_j/(2m−2j−1). The slopes are positive and increasing. Thus G_m(t) ≥ 1 and G_m(t) ≥ F_j + D_j(t−j) for each j everywhere on [0,m].

For the surviving set I of pairs let t=Σ_{i∈I} b_i² and C²=Σ_{i∈I} a_i². The triangle inequality and the KL bound give K ≥ (C−√t)². Using exp(K)G_m(t) ≥ G_m(t)+K and completing the square gives

    exp(K)G_m(t) ≥ F_j−jD_j + (C−√t)² + D_j t
                 ≥ F_j−jD_j + D_j C²/(1+D_j).

Here C²≥A² in every case. This lower bound applies to each middle-row conditional probability after multiplication by exp(K), so averaging preserves it. In even dimension c_m² B_m = n!/n^n. In odd dimension c_m² B_m ((n−1)/n)^(n−1) = n!/n^n. Substitution in (2) proves (1). General nonnegative S follow by continuity from (1−δ)S + δ J/n with the same sign choice. The lower bound uses only arithmetic on a_i and integer binomial coefficients.

This auxiliary inequality alone does not handle every column permutation in A085807. It supplements the exact cofactor bounds in the remaining finite orders. The companion integer verifier checks both parities, sign cuts, piecewise interpolation, and the nontrivial support lines. No Lean kernel receipt for this result is claimed.
