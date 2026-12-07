# A positive trigonometric polynomial annihilating every native gap

Let A be any finite or infinite ordinary B₃ set of integers and Δ its full set of positive differences. Write G(H)=|Δ∩[1,H]|. For any integer H≥1 with G(H)>0 there is a nonzero even trigonometric polynomial K of degree less than 4H with all the following properties:

* K is nonnegative on the whole circle; every Fourier coefficient is real and nonnegative.
* Every coefficient at a nonzero native displacement d∈±Δ is exactly zero, including displacements whose realizing endpoints are arbitrarily far from the origin.
* If m_K is the circle average, K(0)/m_K ≥ G(H)/12.

Consequently the ordinary signed-coefficient Turán extremum T on {0}∪(±Δ∩[−H,H]) is at most 12Q/G(H), where Q may be the smallest power of two strictly larger than 5H. There is an explicit probability measure on its nonzero grid angles such that **every** native displacement of size 1 through H has the **same** strictly negative Fourier coefficient, of magnitude at least G(H)/(12Q).

Here T(B) for a finite symmetric integer support B containing 0 is the supremum of ∑ f(d) over real even functions supported in B, normalized by f(0)=1 and with nonnegative Fourier polynomial on the circle. Write T⁺ if f itself must also be nonnegative. This is the usual Turán support extremum and its pointwise nonnegative variant. For standard definitions and the related finite-group complement duality see Matolcsi and Ruzsa, “Difference sets and positive exponential sums I. General properties,” https://real.mtak.hu/7885/1/Difference%20sets%20and%20positive%20exponential%20sums%20I.%20General%20properties.pdf .

## Capturing gaps even when their endpoints are remote

For each of the finitely many positive gaps ≤H take its unique pair of endpoints, and take the union of these endpoints. In partitions of the integer line into bins of length 2H starting respectively at 0 and H modulo 2H, every interval between such endpoints fits in at least one bin. For instance the two boundary sets alternate H apart; two distinct boundaries cannot belong to the half-open interval (left endpoint,right endpoint] of length ≤H. Choose the partition capturing at least G(H)/2 endpoint pairs. Let F_i be its nontrivial endpoint bins, n_i=|F_i|≥2, M=max n_i. These are finite disjoint subsets of A. Then

    S = ∑ n_i(n_i−1) ≥ G(H),        M² ≤ 2S.

The positions of the bins do not enter the degree of a difference polynomial.

## Exact Fourier coefficients on the original full gap set

Set F_i(θ)=∑_(a∈F_i) exp(2πiaθ) and X_i=|F_i|²−n_i. The polynomial X_i has value n_i(n_i−1) at angle zero, zero mean, and coefficient 1 at each proper signed gap of F_i, with no other coefficients. Consequently its mean square is n_i(n_i−1).

At a nonzero native d with both endpoints in F_i, the coefficient of |F_i|⁴ is 4n_i−4: the positive and negative pairs must be {p,x} and {q,x}, where p−q=d. There are four slot orders for x different from p,q and two each when x=p or q. At a native d external to F_i the coefficient is zero. This follows by applying B₃ to the six sites, just as in FiniteEndpointTripleSmoothing.md. Therefore at every nonzero native displacement,

    coefficient_d(X_i²) = 2(n_i−2) coefficient_d(X_i).

For i≠j, X_i X_j has zero coefficient at every native displacement and at zero. A contribution at a native displacement would express p−q as the sum of two nonzero old directed gaps with four distinct sites in disjoint blocks. B₃ forces cancellation at a common site, which is impossible. At zero use B₂ uniqueness of directed gaps. All coefficients of the products X_i X_j, including squares, are nonnegative.

## Combining arbitrary bin sizes without a logarithmic loss

Put t_i=n_i−2 and choose the rational complex coefficients

    u_i = (M t_i + i M²)/(M²+t_i²).

Here the i multiplying M² is the imaginary unit. These lie in the upper right quadrant. They satisfy |u_i|²=Im(u_i)≤1, Im(u_i)≥1/2, and t_i |u_i|²=M Re(u_i). Define

    K(θ) = |∑ u_i X_i(θ) − M|².

The native coefficients vanish: the diagonal square contributes 2t_i |u_i|² times the native coefficient of X_i; the linear term subtracts 2M Re(u_i) times that coefficient. The mixed terms vanish there. At any other nonzero frequency the linear term is absent, and all cross-weights 2 Re(u_i conjugate(u_j)) are nonnegative. Thus every Fourier coefficient of K is a nonnegative rational number. Its degree is at most 4H−2 because each X_i only uses displacements within a single bin. Orthogonality of the X_i gives m_K=M²+∑ |u_i|² n_i(n_i−1)≤3S. At θ=0 the imaginary part before taking the squared modulus is at least S/2, so K(0)≥S²/4. This proves the three polynomial claims with a single rational construction for all population sizes. For a single bin of size n one can use the simpler polynomial (|F(θ)|²−2(n−1))², whose mean is 2n²−5n+4 and whose peak at zero is (n²−2n+2)².

## A single negative value on every gap

Sample K on angles j/Q, 0≤j<Q. For |d|≤H and Q>5H, finite Fourier orthogonality gives the original coefficient at d without aliasing. Normalize the sampled weights to total one. Their mass at zero is λ=K(0)/(Q m_K)≥G(H)/(12Q). It is less than one since G(H)>0 and the measure has a zero Fourier coefficient at each native d≤H. Delete the zero atom and renormalize. The resulting probability measure on rational angles has Fourier coefficient −λ/(1−λ) at every such native d. This proves the asserted common negative coefficient. More explicitly, for every real signed finite weight vector (w_d) on these positive gaps,

    min_θ ∑_d w_d cos(2πdθ) ≤ −[λ/(1−λ)]∑_d w_d.

For any admissible Turán function f on the native support, its nonnegative Fourier polynomial integrates nonnegatively against this probability measure. This gives ∑ f≤1/λ and hence the claimed upper bound even for signed coefficients. On the complement the normalized coefficients of K itself supply

    T⁺({0}∪([−4H,4H] ∖ (±Δ))) ≥ G(H)/12.

All changes of scale here are explicit. For a complementary upper bound on width H, take any M' sites of A in a length-H interval. Their normalized difference counts form a native-supported nonnegative positive definite sequence of mass M'. Sampling its Fourier polynomial and the admissible complement polynomial on a common grid Q'>2H gives M'T(complement)≤Q': their pointwise coefficient products vanish away from zero and the zero-frequency product is nonnegative. This elementary product bound uses no inverse theorem.

## Consequences for Erdős 41

If A had positive lower cubic density, then A([0,H])≥cH^(1/3) for every large H, and G(H)≥binom(A([0,H]),2)≥c'H^(2/3). The autocorrelation of these initial sites supplies a native-supported admissible function of mass A([0,H]). The preceding upper and lower estimates, also applied with ⌊H/4⌋, give for every sufficiently large H

    T⁺(native, H) ≍ T(native, H) ≍ H^(1/3),
    T⁺(complement, H) ≍ T(complement, H) ≍ H^(2/3).

The constants may depend on the candidate row. Departure from either critical order along a subsequence therefore suffices to force the original zero counting liminf. In particular the unweighted cosine sum on all positive gaps up to H has a negative value of size at least G(H)²/(12Q); in a counterexample this is at least a constant times H^(1/3). The same rational-angle probability measure works for all choices of weights at a given H. The full extremal and trigonometric deductions are written proofs. They do not rule out the case in which both critical estimates hold.
