# The exact Bernoulli factors of the conditional primorial stock

Use the setup of ConditionalStock.md. Freeze every small row through the diameter L≥2 and preserve any compatible k protected offsets. Let n be the other small survivors, d_p=p−k for each remaining prime p, A=∏(1−1/d_p), and W the final number of unmarked survivors. The case n=0 is deterministic.

## A polynomial with only real zeros

If g(z)=E[z^W] is the probability generating polynomial before one more large row with d allowed choices, the new polynomial is

    T_d g(z)=g(z)+(1−z)g′(z)/d.

This follows by conditioning on the present j survivors. They occupy j different allowed classes, so the row decreases j by one with probability j/d. We always have d≥n. Start with g(z)=z^n. Assume inductively that g has only nonpositive real roots. The polynomial H(t)=t^d g(1−1/t) is monic of degree d, since g(1)=1. Its roots all lie in [0,1]; zero roots pad out its degree. Direct differentiation gives H′(t)=d t^(d−1)(T_dg)(1−1/t). Rolle's theorem including multiplicities proves that T_dg again has only nonpositive real roots. Its value at 1 equals 1.

Consequently the final W has precisely the law of a sum of n independent Bernoulli variables with parameters θ_i∈[0,1], allowing zeros as padding. These are distributional factors; the physical survivors are dependent. For the corresponding characteristic polynomial χ(z)=∏(z−θ_i), the rth elementary symmetric sum is

    e_r(θ)=binom(n,r) ∏_p (1−r/d_p).

Thus the Bernoulli parameters are uniquely determined by n,k and the tail primes. This real-rootedness mechanism is classical in occupancy problems. Jim Pitman's *Probabilistic bounds on the coefficients of polynomials with only real zeros*, discussion of classical occupancy on page 16, traces the equal-box result to Lieb and Harris–Park. [Berkeley report](https://statistics.berkeley.edu/sites/default/files/tech-reports/453.pdf).

## An elementary bound on the largest Bernoulli parameter

The row operators commute on factorial coefficients. Apply primes p>(L+1)² first. If their one-point probability is A′ and the corresponding two-point probability B′, their factors have total centered square sum

    Σ_i(θ_i−A′)²=n(n−1)(A′²−B′).

Because B′/A′²=∏(1−1/(p−k−1)²), this sum is O(n²A′²/(L+1)²) by the ordinary integer tail of Σm⁻². Hence every such factor is O(A′). Adjoining another row acts on χ by χ↦(1−n/d)χ+(z/d)χ′. It cannot increase the largest root, as both terms are nonnegative and their sum positive above the current maximum on the positive real axis. Finally A′≪A: parity bounds k≤⌈(L+1)/2⌉, and the reciprocal-prime sum over (L,(L+1)²] is bounded by Mertens. The finitely many small diameters can be absorbed into the constant when n≥1. Thus max_i θ_i≪A.

For L=x^o(1), A tends to zero, and uniformly in the fixed early rows and D the zero-stock probability satisfies

    log Pr(W=0) = −λ−(λ−Var W)/2+O(λ A²),     λ=nA.

In particular its negative logarithm is λ(1+O(A)). Truncating the logarithm after t≥1 terms gives −Σ_{j≤t}(Σ_i θ_i^j)/j with error O_t(λ A^t); the power sums here are given exactly by Newton's identities from the displayed e_r. The classical bound n≪L/log(2L) gives a relative probability asymptotic from the first t terms whenever L(log(2L))^t=o((log x)^(t+1)). This includes every fixed polylogarithmic scale upon taking sufficiently many moments.

## Sharp concentration using the finite multiplicative convolution

There is a uniform sharper statement for all x≥L as L tends to infinity:

    max_i |θ_i/A−1| ≪ 1/log L.

Here and below the n=1 case has θ_1=A exactly, and n=0 has no factors. For n≥2 a row with d allowed choices is multiplicative convolution in dimension n with the polynomial whose roots are n−1 copies of 1 and one copy of 1−n/d. Its normalized elementary coefficients are 1−r/d. For large L the admissible stock bound n+k≪L/log L ensures d>n.

For a polynomial with nonnegative roots b_i, write M(z)=Σ_i b_i/(z−b_i)/n, with inverse on z>max_i b_i. Marcus, Spielman and Srivastava show that S(w)=w M^{-1}(w)/(1+w) is submultiplicative under this finite convolution for w>0. See their *Finite free convolutions of polynomials*, published Theorem 1.13, and [arXiv:1504.00350, section 4.2](https://arxiv.org/pdf/1504.00350).

The one-row estimate can be obtained explicitly. Let z=1+u=M^{-1}(w). For the row with a single lowered root, direct substitution gives

    1−S(w)=1/(d+(n−1)/u),       (n−1)/(n u)≤w.

Thus S(w)≤1−1/(d+n w). With h=n w, submultiplicativity and max_i θ_i<M^{-1}(w) prove

    max_i θ_i ≤ (1+n/h) ∏_p (1−1/(d_p+h)).

The inverse-root polynomial is the convolution of the inverse-root factors, since normalized elementary coefficients reverse and divide by their last coefficient. For one inverse row its exceptional root is 1+n/(d−n). The same computation with the sign reversed gives S(w)=1+1/(d−n−(n−1)/u). This time w≥1/u. If h<min_p(d_p−n), it follows that

    min_i θ_i ≥ (1+n/h)^−1 ∏_p (1+1/(d_p−n−h))^−1.

Take h=L/4. For L large, n+k≪L/log L so all denominators are positive and comparable with p. The two products differ from A by relative factors exp(O((n+h)Σ_{p>L}p⁻²))=1+O(1/log L), using the Chebyshev prime-counting upper bound by partial summation. The prefactor is 1+O(1/log L). The empty tail gives all θ_i=1 directly.

In particular suppose L→∞ and limsup log L/log x<1. Then A is bounded away from 1: the usual Mertens estimate bounds its limsup by limsup log L/log x. Define V₂=Σ_i(θ_i−A)²=n(n−1)(A²−B). Taylor expansion now gives

    log Pr(W=0)=n log(1−A)−V₂/[2(1−A)²]+O(V₂ A/log L).

The implied constant may depend on the fixed gap below one for A. This is uniform in all protected marks and compatible fixed early phases. It includes fixed positive exponents L=x^(β+o(1)), 0<β<1. For such exponents A=β+o(1), since k≪L/log L and Σ_{p>L}p⁻²≪1/(L log L). For n>0 one therefore has −log Pr(W=0)/n→−log(1−β), uniformly even when n varies. A phase with n=0 already has its required word.

The companion finite replay computes the two rational root bounds on 1,472 parameter choices with cutoff choices through 127 and degrees through 12 (the script also loops over the chosen sizes of D). All 18,104 shifted characteristic-polynomial coefficient signs hold exactly as integers. The formulas above and the cited analytic estimates are paper deductions. The separate finite counting kernel is under verification.
