# The critical sphere profile and two pairs of zeros of the original growth polynomial

Write Pₙ(z)=Σ g_d z^d for the *actual signed* four-generator graph at level n, φ=(1+√5)/2 and q=1/φ. For every sufficiently large n there is a computable scale Tₙ satisfying

    (5.3373−o(1)) log n ≤ Tₙ ≤ (3/log φ+o(1)) log n.

The distribution assigning mass g_d q^d/Pₙ(q) to radius d has total-variation distance at most 0.039+o(1) from the uniform distribution on the integers 0,…,⌊Tₙ⌋−1. Furthermore the original unscaled Pₙ has four distinct simple nonreal roots. They consist of two conjugate pairs with upper-half-plane members ζ₁,ζ₂ satisfying

    |Tₙ log(ζ₁/q) − 2π i| < 0.16,
    |Tₙ log(ζ₂/q) − 4π i| < 1.40.

Here log is the principal branch. In particular all four roots approach the same point q on the limiting growth circle from angular distances of order 1/log n. This proves a local part of the original MathOverflow observation on polynomial roots. It does not assert that all roots are circularly distributed or that all adjacent unsmoothed coefficients are unimodal.

## An exact finite probability identity

The infinite signed group has coefficients 1,4,11,20,32,52,84,… and satisfies the Fibonacci equality starting at g₅. Every sufficiently large finite level agrees through g₄. The proven finite upper recurrence gives c_j=g_(j−1)+g_(j−2)−g_j≥0 for every j≥5, where the g's after the diameter are zero. Thus, as an identity of finite polynomials,

    (1−z−z²)Pₙ(z)=A(z)−Cₙ(z),
    A(z)=1+3z+6z²+5z³+z⁴,       Cₙ(z)=Σ_(j≥5) c_j z^j.

The two positive polynomials have Cₙ(q)=A(q). Let K have probability generating function A(qz)/A(q); let J have generating function Cₙ(qz)/A(q). Define Tₙ=EJ and k₀=EK. The initial K is supported on {0,…,4}, and J≥5. Since 1−qz−q²z²=(1−z)(1+q²z), the coefficient at d of (1+q²z)Pₙ(qz)/A(q) is exactly

    P(K≤d)−P(J≤d)=P(J>d)−P(K>d).

At z=1 this gives Tₙ=k₀+(1+q²)Pₙ(q)/A(q), allowing computation directly from the original spheres. Write D for the q-tilted original sphere radius and B for an independent Bernoulli random variable of mean p=q²/(1+q²)<1/2. Then exactly,

    P(D+B=d)=[P(J>d)−P(K>d)]/(Tₙ−k₀).

These are nonnegative probabilities: before depth five they rise with the initial K distribution; from depth four onward they equal a constant times the survival function of J. This identifies the relevant finite loss distribution at all radii.

## Where the loss distribution can occur

Put a=5.3373 and b=3/log φ+0.0001. The earlier strict-prefix proof gives a power-saving relative deficit in the true projective balls compared with the integral balls at r=⌊a log n⌋ and at the neighboring radii. It gives the same relative error in signed sphere sizes there: projective sphere discrepancies are differences of successive ball deficits, the two signed lifts away from the explicit translation corrections give twice the projective answer, and each correction coefficient is bounded absolutely. The summation of c_j q^j up to r telescopes to the constant integral value minus q^r(g_r+q g_(r−1)); this follows either by the recurrence or by the exact coefficient identity above. Comparing with the infinite coefficients therefore gives P(J≤a log n)=O(n^(−δ)) for some δ>0. Changing the floor by one costs the same power saving. At the upper end c_j≤2|SL₂(ℤ/n)|≤2n³, so P(J>b log n)=O(n^(−δ')) for δ'>0. More sharply this last estimate holds with b replaced by 3/log φ+ε for every fixed ε>0. The right tail has a geometric bound at every later index, so all fixed polynomial moments divided by the corresponding powers of log n, as well as the bounded complex exponential moments used below, are uniformly negligible on the discarded tails.

In particular the asserted bounds on Tₙ follow by taking expectations. Let V=Var(J)/Tₙ². From (J−a log n)(b log n−J)≥0 on the indicated interval and the vanishing tail contributions,

    V ≤ (b−a)²/(4ab)+o(1) < 0.006047+o(1).

Indeed the intermediate upper bound for Var(J) is (b log n−Tₙ)(Tₙ−a log n)+o((log n)²); maximizing after division by Tₙ² gives the displayed expression. Except on the tails, |J/Tₙ−1|≤b/a−1+o(1)<0.1681+o(1).

## Total variation of the actual tilted spheres

The law with probabilities P(J>d)/Tₙ differs in total variation by O(1/Tₙ) from the law of D+B: the omitted K tail has total mass k₀, an absolute constant. For m=⌊Tₙ⌋ the exact identity

    Σ_(d≥0) |P(J>d)−1_(d<m)| = E|J−m|

follows by separating d<m and d≥m. After normalizing both laws, their total-variation distance is at most √V/2+O(1/Tₙ).

Removing B has cost O(1/Tₙ) as well. The probability sequence r of D+B is unimodal by the finite survival identity and has maximum at most 1/(Tₙ−k₀). Its discrete difference has ℓ¹ norm at most 2/(Tₙ−k₀). If f is the law of D, then r=(1−p)f+pS f with S the unit shift (sequences extended by zero to all integers). Applying the triangle inequality to the discrete differences gives ‖Δf‖₁≤‖Δr‖₁/(1−2p). Therefore ‖r−f‖₁≤p‖Δf‖₁=O(1/Tₙ). Combining the bounds gives limsup TV <0.039 for the original tilted radii. Nothing in the proof assumes the unweighted original sequence is unimodal.

## Locating the simple roots

In the complex s-plane substitute z=q exp(s/Tₙ). The zero equation for A−C becomes

    Fₙ(s)=e^(−s)A(q exp(s/Tₙ))/A(q) − E exp(s(J/Tₙ−1))=0.

For bounded s the first term differs from e^(−s) by O(1/Tₙ). To bound the other term, use E(J/Tₙ−1)=0 and the integral remainder for the complex exponential. On |s−2πki|=r the upper bound on the modulus of that remainder, after averaging, is

    |E exp(s(J/Tₙ−1))−1|
       ≤ (2πk+r)² V exp(r·0.1681)/2 + o(1).

The absolute value inside the integral depends on the real part of s, which is at most r in absolute value. The negligible tails can be removed even for the exponential moments by the geometric upper bound on c_j q^j.

On the same circle with r<π, |e^(−s)−1|≥1−e^(−r). Otherwise the convergent logarithm series for 1+(e^(−s)−1) gives |log(e^(−s))|<r, contradicting |s−2πki|=r because the principal logarithm there is −(s−2πki). Using a,b above, for k=1 and r=0.16 the error bound without o(1) is less than 0.1291 while 1−e^(−r)>0.1478. For k=2 and r=1.40 the error is less than 0.7464 while 1−e^(−r)>0.7533. Both comparisons are strict.

Rouché's theorem now gives exactly one zero, counted with multiplicity, in each of these two s-disks. They miss s=0; the other zero of 1−z−z² is −φ and is far from q. Hence these are simple zeros of Pₙ itself. The substitution is injective on these bounded disks for all large n, and complex conjugation gives the corresponding two lower-half-plane roots.

The integral marked growth series is in the W03 positive normal-form analysis. The signed Fibonacci upper recurrence is c6c18b6bbd86f4715256e2c8d8b6f50f6e4555a4; the power-saving prefix estimates are 1679efc1d4a81f69aba21f0929d30a56afca46ec and 59de2f44ca3c76f0bc1eb1c77922797126afeaf0.

## Exactly two zeros inside the inner edge

For a sufficiently large absolute C, there are exactly two zeros in the closed disk |z|≤q exp(−C/log n) at every sufficiently large level. They are simple, and converge at a power rate to the two nonreal zeros of z³+4z²+2z+1, approximately −0.244226429±0.474476778 i. In conjunction with the two pairs approaching q, this identifies the inner edge at all principal levels up to order 1/log n.

Indeed A(z)=(1+z)(z³+4z²+2z+1). The cubic has discriminant −107 and its real root lies between −3.52 and −3.50. By the product of its roots the conjugate pair has modulus between 1/√3.52 and 1/√3.50, below 0.54. There are no A zeros in 0.57≤|z|≤q, and its minimum modulus on this compact annulus is a positive constant m. At every sufficiently large n the integral and finite balls agree at least through ⌊log n⌋, already by the elementary norm bound for a word of length at most twice this radius. The norm is at most α^(2⌊log n⌋+1)<n−1, so reducing to ±I forces the word's matrix itself to be ±I; choose the relevant sign in the signed comparison. Hence J>⌊log n⌋. On |z|=q exp(−C/log n) we have |Cₙ(z)|≤A(q) exp(−C) since J, an integer, exceeds log n. Choose C with A(q) exp(−C)<m. Rouché counts precisely the two numerator zeros there, and the denominator has no zeros in that disk. On each small fixed circle about either conjugate zero contained in |z|<0.55 the same comparison gives exactly one zero. Inside that circle the simple-root bound |A(z)|≥c|z−ζ| shows its displacement is O((0.55/q)^log n). All of these bounds are uniform in n.

## A finite, centered version of the zero test

A scale that also accounts for the starting coefficients is M=Tₙ−k₀=(1+q²)Pₙ(q)/A(q). Both simple-root conclusions hold with Tₙ replaced by M because they differ by a fixed constant and the analytic estimates have a strict margin. There is also a computable exact sufficient test for an individual n. For k≥1 and 0<r<π put

    E = (2πk+r)²/(2M²) · [
          E[(J−Tₙ)² exp(r|J−Tₙ|/M)]
           + eʳ E[(K−k₀)² exp(r|K−k₀|/M)] ].

If E<1−exp(−r), the disk |s−2πki|<r contains one simple zero of A(q exp(s/M))−Cₙ(q exp(s/M)). When the exponential map is injective there and the disk avoids preimages of q and −φ, it gives one simple zero of Pₙ. This follows by applying the centered exponential remainder separately to K and J after multiplying the zero equation by exp(−sTₙ/M); its leading terms are exactly exp(−s)−1. It accounts for the finite starting offset without an asymptotic error term.
