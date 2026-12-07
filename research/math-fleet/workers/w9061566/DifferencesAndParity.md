# Translation and parity tests for an additive basis

The first result bounds changes in the representation counts R(n) when the target moves. The second bounds overlap within the summand set A when the summands move. The last construction tests what the variance and parity conditions can establish about the original self-convolution. All three sections are mathematical proofs.

# Changes in the ordered representation count

Let A be a nonempty set of nonnegative integers and R(n) the number of ordered pairs in A with sum n. Put R(n)=0 for n<0. For 0<u<1, let E denote expectation under the probability weights (1−u)uⁿ for n≥0, and put μ=E R(n).

For every positive integer h and every u, the following inequality holds:

    E[(R(n)−R(n−h))²] · E[R(n)²] ≥ μ².                         (1)

In particular, an asymptotic basis with a finite eventual representation cap changes representation count on a positive fraction of the first N targets under translation by h. The fraction is bounded away from zero uniformly for any sequence 1≤h=h(N)=o(N). Both upward and downward changes have positive lower frequency.

## Proof of the moment inequality

Write F(z)=∑_{a∈A} zᵃ, r=√u and H(θ)=|F(r exp(iθ))|²/F(u). All circle integrals use Haar probability measure. Then ∫H=1 by Parseval, since the coefficients of F are zero or one. Since the coefficients of F² are R(n), we also have S=∫H²=E[R(n)²]/μ and S≥1. Absolute convergence at r<1 justifies these operations without a bound on R.

Set ρ=u^{h/2} and D=∫|1−ρ exp(ihθ)|²H². Parseval gives E[(R(n)−R(n−h))²]=μD. For any λ>0, weighted Cauchy–Schwarz gives

    (D+λS) ∫1/(1+ρ²+λ−2ρ cos(hθ)) ≥ (∫H)²=1.

The integral equals 1/√((1+ρ²+λ)²−4ρ²), by the elementary Poisson integral and invariance of Haar measure under multiplication of the angle by the positive integer h. The reciprocal is √((1−ρ²−λ)²+4λ)≥2√λ. Taking λ=1/S² yields D≥1/S and proves (1).

There is also an explicit correlation bound. Put C=∫H² cos(hθ). For every 0≤t<1, the same Cauchy–Schwarz argument, applied to |1−t exp(ihθ)|², gives (1+t²)S−2tC≥1−t². If C≥0 choose t=C/(S+1)<1 to get C≤√(S²−1). For C<0 the same upper bound is immediate. Thus the exact lower bound is

    E[(R(n)−R(n−h))²] ≥ μ [(1+ρ²)S−2ρ√(S²−1)].

The correlation bound is sharp among ordered representation functions. For A={0,h,2h,…}, H=(1−ρ²)/|1−ρ exp(ihθ)|², S=(1+ρ²)/(1−ρ²), and C=2ρ/(1−ρ²). This example concerns the bound on C and has unbounded representation count.

## From geometric weights to proportions of targets

Assume A+A contains every sufficiently large natural number and R has global cap M. An eventual cap can be enlarged to include the finitely many early values. Since R(n) is even outside {2a:a∈A}, a represented n outside that set has R(n)≥2. The diagonal has geometric probability (1−u)F(u²)≤(1−u)√(M/(1−u²))→0, so μ≥2−o(1). Also E[R²]≤Mμ. By (1),

    Pr(R(n)≠R(n−h)) ≥ μ/M³ ≥ 2/M³−o(1),

uniformly in h≥1. Fix c>log(M³/2) with c>0, and take u=1−c/N for all sufficiently large N. The geometric mass in [0,N) of any set is at most c/N times its cardinality, and the tail mass tends to exp(−c). Dropping the at most h initial indices gives, for any sequence of positive shifts h=o(N),

    liminf (1/N) #{h≤n<N : R(n)≠R(n−h)} ≥ (2/M³−exp(−c))/c > 0.

To obtain both directions separately, sum the signed integer differences over h≤n<N. The sum is the difference between the last and the first h values of R, of magnitude at most Mh. The total absolute variation is at least the number of changes, and each absolute difference is at most M. Each sign therefore occupies at least (2/M³−exp(−c))/(2Mc) of the prefix in the limit inferior. These explicit constants use only a global cap. The argument leaves open whether the cap itself must fail.

An alternative assumption dispenses with the pointwise cap. Suppose liminf μ>0 and E[R^{2+η}] is bounded as u→1 for some fixed η>0. Equation (1) then forces a positive uniform lower bound on E[(R(n)−R(n−h))²]. By Hölder, for Δ=R(n)−R(n−h), Pr(Δ≠0)≥E[Δ²]^{(2+η)/η}/E[|Δ|^{2+η}]^{2/η}. The denominator stays bounded since E|Δ|^{2+η}≤2^{2+η} E[R^{2+η}]. This recovers positive ordinary lower proportions of changes in the same range h=o(N).

## The two extreme levels under a cap of seven

Suppose the eventual cap is six or seven. More generally write a=2, b=2⌊M/2⌋ for an eventual cap M with b≥6. Outside negligible mass the values of R lie in [a,b]. Therefore E[R²]≤(a+b)μ−ab+o(1). For h=o(T), T=1/(1−u), we have ρ→1 and bounded S, so the correlation estimate yields E[(R(n)−R(n−h))²]≥2μ/(S+√(S²−1))−o(1). Put L=a+b and P=ab. Then (L−S)μ≥P−o(1). For t=S+√(S²−1) one has (L−S)t=Lt−(t²+1)/2≤(L²−1)/2. Consequently

    E[(R(n)−R(n−h))²] ≥ 4ab/((a+b)²−1)−o(1).

Under cap seven this is 16/21−o(1). The shifted diagonal and the first h indices also have mass o(1), so all differences are in {0,±2,±4} up to negligible mass. The probability of a change is at least 1/21−o(1). Moreover, a change of size two touches the fourfold level. The Abel upper bound Pr(R=4)≤1/16+o(1) in Fluctuations.md thus bounds the total contribution of those size-two changes to the squared moment by 4·(2/16)+o(1)=1/2+o(1). The remaining squared variation comes from direct jumps between two and six. It follows that

    Pr({R(n),R(n−h)}={2,6}) ≥ 11/672−o(1).

For every sequence h=o(N), the fraction of the first N targets displaying this direct jump therefore has positive limit inferior. For example with u=1−6/N the fraction has limit inferior at least (11/672−exp(−6))/6. The proof accommodates a different shift at each N.

## Earlier variation results

Erdős, Sárközy and Sós studied consecutive differences in the ordered representation function in “Problems and results on additive properties of general sequences, III.” Min Tang extended mean-square estimates for consecutive differences to higher-order representation functions. The formulas here specify the normalization, the finite-scale product of moments, and the range of moving shifts. No priority claim is made. See [the original paper](https://real-j.mtak.hu/5464/1/StudScientMath_22.pdf) and [Tang's paper](https://doi.org/10.1017/S0004972700038697).

Section 4 of [Kiss and Sándor](https://arxiv.org/abs/1804.07560) compares norms of a polynomial times F and the same polynomial times F². Applied to 1−zʰ, their comparison gives ‖(1−zʰ)F²‖₂≥‖(1−zʰ)F‖₂²/2 on the circle of evaluation. Each run of A with spacing h has length at most M under a global cap M, by pairing opposite elements in the run. Its lowest member carries at least a 1/M fraction of its weight under uᵃ. Summing over runs gives ‖(1−zʰ)F‖₂²≥F(u)/M. These estimates already imply the qualitative positive-density conclusion with a weaker constant. Equation (1) instead uses the exact second moment and does not assume a finite cap. The fourfold upper bound used for the two-to-six jumps is also discussed by [Li and Zhang](https://doi.org/10.4064/aa260528-23-7).

# Summand overlaps under a bounded representation cap

Let A be an asymptotic basis of order two in the nonnegative integers, with ordered representation function R(n) and an eventual cap M. Write F(z)=∑_{a∈A}zᵃ, 0<u<1, r=√u and T=(1−u)⁻¹. Give n the geometric law (1−u)uⁿ, let μ=E R(n)=F(u)²/T and set m_q=E(R | n mod q). For a positive integer h define

    ρ_h = u^{h/2} ∑_{a∈A, a+h∈A} uᵃ / F(u).

This normalized, weighted overlap is sensitive to pairs *of summands* at distance h. Positive shifts in the following statement may change with u and need not be small.

Let K be a finite set of k distinct positive shifts. With J(v) denoting the circle average of |1−v exp(iθ)|⁻¹ and M₀ any global cap for R, one has

    √E Var(R | n mod q) ≥ √{μ(1+2∑_{h∈K}ρ_h²)} − M₀√{(2k+1)q/T} J(r^q).     (1)

**Proof.** On the unit circle with normalized Haar measure write H(θ)=F(r exp(iθ))², G(θ)=∑_{n≥0}m_q(n)rⁿ exp(inθ) and B=|H−G|. Parseval gives ‖B‖₂²=T E Var(R | n mod q). Pointwise one has |B−|F(r exp(iθ))|²|≤|G|. The Fourier coefficients of |F(r exp(iθ))|² at frequencies 0 and ±h are F(u) and F(u)ρ_h respectively. Absolute convergence justifies collecting terms. Thus each of the corresponding Fourier coefficients of B differs from its stated value by at most ‖G‖₁. Project onto the 2k+1 orthonormal characters at 0 and ±K and use the Euclidean triangle inequality, obtaining

    ‖B‖₂ ≥ F(u)√{1+2∑ρ_h²} − √{2k+1} ‖G‖₁.

Writing G=P(r exp(iθ))/(1−r^q exp(iqθ)) gives ‖G‖₁≤M₀√q J(r^q). Indeed, averaging |P|² over each q-point fiber of exp(iqθ) cancels all cross terms and leaves at most qM₀². This proves (1).

In particular assume q=o(T) and (2k+1)(q/T)[1+log(T/q)]²→0. Then the error term on the right of (1) tends to zero. Squaring incurs o(1) uniformly, since the norm of the projection of |F|² is bounded by ‖F²‖₂≤M₀√T. Therefore

    E Var(R | n mod q) ≥ μ + 2μ∑_{h∈K}ρ_h² − o(1).                         (2)

**Caps six and seven.** Suppose the eventual cap is at most seven. Apart from finitely many targets and {2a : a∈A}, all R-values belong to {2,4,6}. These exceptions have geometric mass o(1) because ∑_{a∈A}u^{2a}=F(u²)=O(√T). Almost everywhere up to this error the expression (R−2)(6−R) equals four exactly at R=4 and vanishes otherwise. Combining (2) with total variance and expanding gives

    2μ∑_{h∈K}ρ_h² + 4 Pr(R=4) + Var(m_q) + (μ−7/2)² ≤ 1/4 + o(1).          (3)

For q=1 this implies, uniformly in every single shift h, even when h depends on T,

    ρ_h ≤ √(7/2−2√3)+o(1) = 0.18946869…+o(1).

Indeed μ≥2−o(1), and [1/4−(μ−7/2)²]/(2μ)=7/2−μ/2−6/μ≤7/2−2√3. The same constant bounds the Euclidean norm of ρ_h over *any* k=o(T/(log T)²) positive shifts. If h=o(T), u^{h/2}→1, so this bounds the fraction of weighted summands a for which a+h also belongs to A. A summand set exceeding this bound on any sequence of scales cannot be an asymptotic basis with limsup R≤7.

The inequality identifies an obstruction from frequently repeated differences and leaves the case of uniformly dispersed differences open. The finite-plane three-parabola family in IntervalConstruction.md illustrates the difficulty. For any nonzero fixed vector (s,t), counting pairs from two graphs with coefficients c,d amounts to solving c x²−d(x−s)²=t. For c≠d this gives at most two solutions, while for c=d it gives at most one for s≠0 and none when s=0 and t≠0. Thus every nonzero difference has at most 18 ordered representations. Since the family has at least p members, all normalized nonzero overlaps are at most 18/p, although its two-fold sum covers the entire plane with bounded multiplicity. This provides a finite-group check on the mechanism. The integer lift with extra translated copies has a different difference profile.

## A positive-density consequence for eightfold representations

Suppose R has an arbitrary finite eventual cap, and let H≥8 be an even upper bound for all sufficiently late even values. Put S=∑_{h∈K}ρ_h² and s₀=7/2−2√3. The same identity with total variance works when higher levels occur, since

    E[(R−2)(6−R)] = 4 Pr(R=4) − E[(R−2)(R−6) 1_{R≥8}] + o(1).

With q=1, combining this identity with (2) and dropping the fourfold contribution gives

    (H−2)(H−6) Pr(R≥8) ≥ (μ−2√3)² + 2μ(S−s₀) − o(1).                       (4)

Indeed the right-hand side before completing the square is (μ−7/2)²+2μS−1/4. As μ≥2−o(1), a weighted overlap profile satisfying liminf_{T→∞} S>s₀ therefore guarantees positive **ordinary lower density** of targets having at least eight ordered representations. Explicitly, put δ=liminf S−s₀>0 and a=4δ/[(H−2)(H−6)]. Equation (4) gives liminf of the geometric probabilities at least a. For any c>log(1/a), use u=1−c/N. The geometric mass on a subset of [0,N) is at most c/N times its cardinality, and the tail mass tends to exp(−c). Consequently the ordinary lower density is at least (a−exp(−c))/c. A strict overlap excess on a subsequence of T similarly implies positive ordinary upper density.

# A bounded profile with the diagonal parity of a sparse summand set

For a sequence `R(n)`, write \(G(z)=\sum_{n\ge0}R(n)z^n\). For \(0<u<1\), give the integer \(n\) weight \((1-u)u^n\) and put \(T=(1-u)^{-1}\). The following construction tests which restrictions on ordered representation counts follow from parity and geometric averages.

There exist a deterministic set \(D\subseteq\mathbb N_0\) and an integer sequence \(1\le R(n)\le7\) with all of the following properties. Write \(F_D(z)=\sum_{a\in D}z^a\).

- For every \(n\), \(R(2n)\equiv 1_D(n)\pmod2\) and \(R(2n+1)\) is even.
- \(D(x)=|D\cap[0,x]|\sim\sqrt{14/\pi}\,\sqrt{x}\). Both \((1-u)G(u)\) and \((1-u)F_D(u)^2\) tend to \(7/2\). Also \(G(-u)>0\) for every \(0<u<1\).
- For every sequence of positive integers \(q=q(u)=o(T)\), the same profile satisfies \(\mathbb E_u\operatorname{Var}_u(R\mid n\bmod q)\to15/4\).
- \(R(n)\) differs from the ordered self-convolution of \(1_D\) at infinitely many targets.

## Construction and radial estimates

Let \(c=\pi/7\), \(B=\{0\}\cup\{\lfloor c j^2\rfloor:j\ge4\}\), and \(D=2B\cup(2B+1)\). In particular \(0,1\in D\). Independently for \(k\ge1\), take \(X_k=2\) with probability \(5/8\) and \(X_k=6\) with probability \(3/8\). Put \(R(0)=1\), \(R(1)=2\), and, for \(k\ge1\), set
\[
R(2k)=X_k+1_D(k),\qquad R(2k+1)=X_k .
\]
These definitions verify the cap and the two pointwise parity conditions. Since \(B(x)\sim\sqrt{x/c}\), the two disjoint copies forming \(D\) give the stated asymptotic for \(D(x)\). For \(t=-\log u\), partial summation gives
\[
F_D(e^{-t})=t\int_0^\infty D(x)e^{-tx}\,dx
\sim \sqrt{14/\pi}\,\Gamma(3/2)t^{-1/2}.
\]
Here \(D(x)=O(1+\sqrt x)\) supplies domination after changing variables to \(tx\). As \(\Gamma(3/2)=\sqrt\pi/2\) and \(t\sim 1/T\), this gives \(F_D(u)^2/T\to7/2\). The geometric mass of the modified diagonal sites \(2D\) is \(F_D(u^2)/T=O(T^{-1/2})\). The strong law and Abel summation applied to the paired independent variables give \(G(u)/T\to\mathbb E X_1=7/2\) almost surely.

The term from \(1\in D\) combines with the first two coefficients to give
\[
G(-u)=(1-u)^2+(1-u)\sum_{k\ge1}X_k u^{2k}
       +\sum_{k\in D,\ k\ge2}u^{2k}>0 .
\]
Thus the sign constraint holds on the entire negative radius. These conclusions concern the limiting positive-ray means and the sign on the negative radius.

## Conditioning on every sublinear period

First analyze the exactly paired sequence \(Y(2k)=Y(2k+1)=X_k\) for \(k\ge0\), adjoining an independent \(X_0\). Write \(m=7/2\), \(v=\operatorname{Var}(X_k)=15/4\), and
\[
D_q^*=\mathbb E_u[(\mathbb E_u[Y\mid n\bmod q]-m)^2].
\]
For \(q\ge2\), each residue class contains at most one index from each independent pair. Within that class the normalized weights are \((1-u^q)u^{qj}\), \(j\ge0\). Summing their squares gives \(\mathbb E_X D_q^*=v(1-u^q)/(1+u^q)\). For \(q=1\) the weights of both members of a pair add, giving \(v(1-u^2)/(1+u^2)\).

Changing one \(X_k\) changes \(D_q^*\) by at most \(32(w_{2k}+w_{2k+1})\), where \(w_n=(1-u)u^n\). This follows by subtracting two squared conditional means about \(m\), then summing with the class weights. The sum of the squared pair weights is \((1-u^2)/(1+u^2)\le2/T\). Bounded differences therefore gives, for each fixed \(\epsilon>0\), a tail at most \(2\exp(-c_0\epsilon^2T)\) with an absolute \(c_0>0\), uniformly in \(q\). Truncation gives the same estimate for the countable sequence. A union bound over \(q\le T\) and Borel–Cantelli at integer \(T\) give almost sure uniform convergence \(D_q^*-\mathbb E_XD_q^*\to0\). At successive real and integer scales the geometric laws differ by \(O(1/T)\) in total variation, as follows by differentiating their weights and summing. The least squared error over predictors taking values in \([2,6]\) therefore changes by \(O(1/T)\), uniformly in \(q\).

The strong law and Abel summation give \(\mathbb E_u[(Y-m)^2]\to v\). Subtracting \(D_q^*\) gives the conditional residual variance, which tends to \(v\) for every \(q=o(T)\). Replacing \(Y\) by \(R\) changes the optimal squared error by \(O(T^{-1/2})\), uniformly in \(q\). Indeed the sequences differ only at the first two sites and the modified diagonal, the predictors may be clipped to \([1,7]\), and the loss is bounded there.

## The remaining coefficient condition

The parity data determine the only candidate set \(D=\{k:R(2k)\ \text{is odd}\}\). The exact additional test is
\[
R(n)=\sum_{a=0}^n 1_D(a)1_D(n-a)\qquad\text{for every }n.
\]
This criterion is equivalent to \(G(z)=F_D(z)^2\) as power series. It follows directly by pairing the off-diagonal ordered representations. Charles Helou gives the intrinsic characterization in *Integers* 17 (2017), A44, Corollary 3. [Paper](https://math.colgate.edu/~integers/r44/r44.pdf)

For the fixed \(D\) above, its ordered counts at odd targets are deterministic. The constructed values there are independent, and each has probability at most \(5/8\) of matching a prescribed value. Their probability of agreeing on any infinite tail is zero. Almost surely the construction therefore has infinitely many discrepancies while satisfying all of the stated tests.
