# Seven-factor positive-density competing residuals

This sharpens the eight-factor statement at df38adaf53c0207a6368e543b71e67b1d8a77386 using the actual weighted sieve integral rather than its coarser two-parameter majorant. On the same positive fraction of original prime-square shell inputs (in the sense of a positive constant lower bound, not necessarily the identical set), there is an eligible noncentral competing residual strictly between adjacent squares, squarefree, private to its displacement, with at most **seven** prime factors, all exceeding X^(1/21). Here X<m<=2X is the dyadic prime-root interval. This is not the unrestricted H2 theorem, nor a prime witness.

## Analytic setup and exact threshold

Use the uniform dimension-two sequence m^2-d of the eight-factor proof, with the same separated baseline cylinder and d nonzero, |d|=O(X). In the notation of Johnston–Thomas, The sum of a prime power and an almost prime, Lemma 2.5, equation (2.6), https://doi.org/10.1515/forum-2025-0172 , take tau=1/2, mu0=401/100, u=23/10, v=20. These satisfy u>1/tau, v>u, tau*v=10>beta2. The conditions on dimension, BV weighted remainder, square divisors and size are exactly those checked for the eight-factor result, independent of u,v. Denote the cardinality by M~X/log X. The weighted sieve requires r strictly above

  N = tau*mu0*u - 1 + (2/f2(tau*v)) integral_u^v F2(v*(tau-1/s)) (1-u/s) ds/s.

Set U=tau*u=23/20 and V=tau*v=10. Rescale s by tau and then change variables t=V*(1-1/s) in the rescaled integral. Its integrand is F2(t)*(1-U+U*t/V)/(V-t), and its limits are 30/23 and 9. The constant term is exactly 3.6115.

The accompanying integer certificate encloses F2, f2 and the integral using step 1/100 and scale 10^12. It gives I <= 1.498411826545, f2(10) >= 0.994905458436, and N <= 6.623669274658 < 7. There is no numerical ODE approximation or floating-point rounding assumption.

## Enclosure proof

Use the published DHR equations and monotonicity (F decreases to 1 and f increases to 1), with 5.35<alpha2<5.36 and 4.26<beta2<4.27. These brackets and the equations are in Almost-prime polynomials at prime arguments, section 4, https://doi.org/10.1016/j.jnt.2017.08.011 . Set C=8 exp(2 gamma), H=C*sigma2 and R=H/s^2. The elementary constants 25.37<C<25.39 follow e.g. from 0.5772<gamma<0.5773. For 0<s<=2, R=1. For s>2, R'=-2H(s-2)/s^3. On a grid interval [a,b] above 2, monotonicity of sigma2 bounds the decrement of R between H(a-2)*(a^-2-b^-2) and H(b-2)*(a^-2-b^-2). All delayed grid entries are already known. Multiplying by s^2 gives H bounds, hence F2=C/H up through 5.35. At 5.36 use F2(5.36)<=F2(5.35), and F2(5.36)>= (5.35/5.36)^2 F2(5.35), since s^2 F2(s) is increasing on both sides of alpha (before alpha this follows from R decreasing; after alpha from the DHR equation).

After alpha, (s^2 F2)'=2s f2(s-1); since f2 increases, bound its integral on [a,b] by (b^2-a^2) times the left and right delayed f2 bounds. For the lower function, (s^2 f2)'=2s F2(s-1) after beta. Start its lower sum at 4.27 with zero, and its upper sum at 4.26 with zero, thereby bracketing the unknown exact start. F2 is decreasing, so use the right delayed bound for the lower sum and the left for the upper. These recurrences preserve outward bounds by induction. Monotone clipping and 0<=f2<=1<=F2 are legitimate. The verifier rounds every division outward using nonnegative BigInts. For the integral, the rational factor (1-U+Ut/V)/(V-t) is increasing and nonnegative on the true interval; the upper Darboux product on each full cell uses F2 at the left and the rational factor at the right. Enlarge the first partial cell to width 1/100, using its nonnegative upper product. All remaining cells are exact widths. This proves the stated strict rational inequality.

## Returning to the original domain

The weighted sieve consequently gives a uniform lower bound c M V_d(M^(1/20)) for qualifying m, with Omega(m^2-d)<=7 and smallest factor >=M^(1/20)>X^(1/21) for sufficiently large X. The original eight-factor proof's positive second-moment argument applies unchanged: normalize by this cutoff product; for an upper bound on pair survival use X^(1/3000); uniform Mertens product comparisons hold between these fixed powers, and the diagonal is bounded since there are order (log X)^2 candidate shifts. The prior squarefree/private-factor exclusion in 4e51ec193b4f074e44fffdafb2c8a8e3d7c869ab removes o(1) root primes; all selected factors exceed its polylog cutoff. Thus a fixed positive fraction survives averaging over the separated original rectangle. Every such witness is an eligible competing residual on the original domain, not a shifted artificial sequence. The original H1, H2 and root remain open.

Scope: mathematical proof using published DHR bounds and the previous uniform shell sieve and second-moment lemmas; the integer threshold is independently executable, not a Lean kernel proof. The previous eight-factor result remains intact.


## Stronger power cutoff, and independent replay

The same theorem actually holds with each factor exceeding X^(1/15). Choose U=63/50, V=29/4, hence u=63/25, v=29/2. The hypotheses still hold. The upper Darboux sum in dhr-seven-strong-cutoff.js is I<=1.410495449527, with f2(V)>=0.981580885320; it gives N<=6.926526072974<7. The cutoff M^(2/29) exceeds X^(1/15) for sufficiently large X. All second-moment, squarefree and private-factor arguments are unchanged. This stronger explicit cutoff is the final statement.

A separate native Python Fraction implementation verify-dhr-seven-native.py uses mesh 1/200, scale 10^16, and exact first-cell width, rather than enlarging that cell. It additionally derives C bounds using 10000 harmonic terms, rational atanh log bounds, a rational exponential Taylor tail and H_n-log(n)-1/(2n)<gamma<H_n-log(n). It gives N<=6.6061201790260378 for U=23/20,V=10 and N<=6.9067495807650651 for U=63/50,V=29/4. Both are strict rational upper bounds. For completeness, H is increasing: H'(s)=2(H(s)-H(s-2))/s above 2, H(s)=s² initially; a first loss of strict increase is impossible because the preceding two-unit interval is strictly increasing. The proof uses the published DHR alpha/beta brackets and the previous uniform shell hypotheses; no kernel verdict is claimed.

Pinned executable/receipts: initial JS 46172e0c758b95e96791d8483e9f1f4500a57990 / c7077076a981f64dcbaf9c8f9030484fb2c45181; stronger JS 3f780e4df54a57c610bb4fe9454250d1671d702f / 74621175265273e2546c973fb36f3b697804bd2c; native Fraction f6067b18c30e71ee192cf2cf7128dce27decf522 / b762652977469c0a49ad0654a51c2a6888f175e7.


## Final one-fourteenth cutoff

A finer native Fraction enclosure (mesh 1/1000, still using the original broad alpha/beta brackets) gives an improved explicit cutoff. Take U=127/100 and V=699/100, so u=127/50, v=699/50, and tau=1/2. The new exact bounds are f2(V)>=0.9770435540143249 and I<=1.4155638591964236. Hence N<=6.9903474045202480<7. Since 1/v=50/699>1/14, every selected prime factor exceeds X^(1/14) for large X. This is the final strengthened seven-factor result on the same positive-density original shell domain. The complete native source and receipt are 72fed24df886e46c67d1905d5157364e855a60ea and 788c4d093f8aa3b4fe838903731dc2c8be0f582b. No claim of six factors, primality, unrestricted H2, or Lean acceptance.
