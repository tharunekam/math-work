# How many zeros approach the positive critical point?

Let L=log n, q=(√5−1)/2, and let Pₙ be the original signed growth polynomial. For every sequence R=Rₙ→∞ with R=o(L), let Nₙ(R) count the zeros with |ζ/q−1|≤R/L, with multiplicity. Then

    0.355 ≤ liminf Nₙ(R)/R ≤ limsup Nₙ(R)/R ≤ e(3/log φ)/π < 5.40.

In particular each annulus R/(16L)<|ζ/q−1|≤R/L contains at least (0.0175−o(1))R zeros. Half lie in each open half-plane by conjugation and positivity on the real interval. On any such scale the number of *distinct* zeros in the outer disk also tends to infinity, without a claimed linear rate for distinct roots. These conclusions hold through all integers n, without assuming unimodality. The precise limiting zero density or a full limiting circle remains undetermined.

## Inputs from the actual sphere counts

Write D for the random radius with masses g_d q^d/Pₙ(q), a=5.3373, and b=3/log φ+0.0001. For each closed interval strictly inside (0,a), the probability D/L lies in it has a positive lower limit if the interval has positive length. This follows from the previously proved identity for D+B, where B takes values 0 and 1: at each radius in this interval its probability is (1−o(1))/(EJ−EK), uniformly, and EJ is bounded above by (b+o(1))L. Shorten both ends of the interval by 1/L to pass to D. Also P(D>bL) is power-saving by g_d≤n³ and the geometric tail. We use the genuine O(L) diameter bound, so that D≤CL uniformly, with absolute C. The proof at fixed b works for every b>3/log φ.

Set F(w)=Pₙ(q(1+w/L))/Pₙ(q)=E(1+w/L)^D. Then F(0)=1 and its zeros are w=L(ζ/q−1). All R in the following estimates can vary with n as in the theorem. If t=λR with fixed λ>0, restrict the expectation at t to any nonempty interval in (a−ε,a), and at −t to an interval in (0,ε). Positivity, the preceding lower mass bound, and log(1±t/L)=±t/L+O((t/L)²) give

    liminf [log F(t)+log F(−t)]/t ≥ a.

Here ε is sent to zero. For each fixed s>0, uniformly on |w|=sR the upper estimate is

    log |F(w)| ≤ b (Re w)₊ + o(R).

Indeed on D≤bL use log|1+w/L|≤Re(w)/L+O((R/L)²). On the omitted part the polynomially small tail probability absorbs exp(O(R)) since R=o(L) and D≤CL. Taking the logarithm of the sum costs at most a constant. At all radii the simpler bound log|F(w)|≤C|w| holds.

## A zero count from the product on opposite real radii

Write H(r)=∫₀ʳ Nₙ(u)du/u. Jensen's formula, including boundary zeros by continuity, identifies this with the circular mean of log|F|. Hence 0≤H(r)≤Cr globally and limsup H(sR)/R≤Bs for fixed s, where B=b/π. From Nₙ(R)≤H(eR), and then letting b decrease, one obtains the stated upper bound.

For the lower bound let w_j be all roots with multiplicity. Multiplying the two finite products at t and −t and taking absolute values gives

    log F(t)+log F(−t) ≤ Σ_j log(1+t²/|w_j|²)
      = ∫₀^∞ [4t²r/(r²+t²)²] H(r) dr.

The equality follows by two integrations by parts, or by integrating each individual log-positive Jensen term. Boundary terms vanish by H(r)≤Cr and by the absence of roots near 0 at each individual n.

Suppose on a subsequence Nₙ(R)≤kR, with k=0.355. Set s₀=k/B. On s₀≤s≤1 integrate Nₙ(u)≤kR up to sR from s₀R, giving

    limsup H(sR)/R ≤ k(1+log(s/s₀)).

This improves Bs on that interval by Δ(s)=Bs−k(1+log(s/s₀)). Elsewhere retain Bs. After replacing r by Rs, the global bound Cs is integrable against W(s)=4λ²s/(s²+λ²)², so the reverse Fatou inequality applies with this majorant. The integral of W(s) Bs over the full positive axis is πBλ. Consequently

    a ≤ b − λ⁻¹ ∫_{s₀}¹ W(s) Δ(s) ds.

Take λ=1/3. The subtracted integral before division by λ is

    −2λ²/(1+λ²) [B−k(1+log(1/s₀))]
    +2Bλ [atan(1/λ)−atan(s₀/λ)]
    −2k log( sqrt((s₀²+λ²)/(1+λ²)) / s₀ ).

With the displayed b the resulting upper bound is between 5.3259 and 5.3261, strictly below 5.3373. This rules out the subsequence. The annulus estimate follows by subtraction at R and R/16. These numerical constants are conservative. The lower inequality uses only the proven input window. It is not a fitted slope from the finite examples.

## Distinct roots on every such scale

For any subsequence, extract another on which D/L has a weak limit. Its support is bounded and includes the interval [0,a] by the positive lower estimates on subintervals. On compact sets F therefore converges locally uniformly to f(w)=∫exp(wx)dμ(x), since (1+w/L)^d−exp(wd/L) tends uniformly to zero for d≤CL. This entire function has exponential type and is bounded on the imaginary axis. If it had only finitely many zeros, Hadamard factorization would give f(w)=p(w)exp(Aw+B). Boundedness on both imaginary half-axes forces Im A=0 and p constant. Then f(0)=1 implies f(w)=exp(Aw), which forces the variance of μ to be zero by the first two derivatives at zero. This contradicts its support. Thus f has arbitrarily many distinct zeros in a finite disk chosen for each desired number. Small disjoint contours around them and Rouché transfer at least one distinct zero in each to F. This excludes every subsequence with a fixed bound on the distinct-root count as R→∞.

The tilted identity and prefix bound are in 6803bb617373edfb9589a94dbd3a6b04f92b12b1 and its cited inputs; an explicit uniform diameter estimate is 4cf19e00ecba1e63f2062c18b3783f13751bdd9a. For the standard finite-order factorization see M. Taylor, *Introduction to Complex Analysis*, Theorem 9.12, https://mtaylor.web.unc.edu/wp-content/uploads/sites/16915/2018/04/complex.pdf . No Lean verification of this analytic theorem is claimed.
