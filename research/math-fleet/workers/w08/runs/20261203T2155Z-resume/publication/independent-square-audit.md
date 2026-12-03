# Review of the square matching transform

The square queue and prefix identities yield the stated partial zero-free radius. I checked the order-statistic coupling, the conditional second moment of the linearization error, the small- and large-time integrals, the marginal prefix density and beta integral (with separate terminal stage), the Hölder weights, and the uniform complex comparison. The proof gives no conclusion at the conjectured radius n. A check on the mean is E Cₙ = ∫ θ(t)[1−exp(−nt)]dt = ∑_{j=1}^n j⁻².

## Exact variance of the linear influence

Let p(t)=1−exp(−t), q(t)=t exp(−t), θ(t)=q(t)/p(t). Set J(t)=[B(t)−θ(t)D(t)]/p(t), where B indicates that a given customer is alive and D indicates that the customer has arrived. Its integral is the centered individual influence. For s≤t, the four joint probabilities E[B(s)B(t)], E[D(s)B(t)], E[B(s)D(t)], and E[D(s)D(t)] are respectively s exp(−t), s exp(−t), q(s), and p(s). Consequently

$$E[J(s)J(t)]=s e^{-t}(1-\theta(s))/(p(s)p(t)).$$

The square of ∫|J(t)|dt is integrable by the exponential bound in the manuscript. Fubini and ∫ₛ^∞ exp(−t)/p(t) dt = −log p(s) give

$$\sigma^2/2=\int_0^\infty s\,(1-\theta(s))\,[-\log p(s)]/p(s)\,ds.$$

Writing x=p(s), L=−log(1−x), K=−log x, this is ∫ LK/[x(1−x)] dx − ∫ L²K/x² dx over (0,1). The first integral equals 2∫ LK/x by symmetry. Integrating the second by parts with primitive −(1−x)/x for x⁻² gives 2∫ LK/x − ∫(1−x)L²/x². Both boundary terms vanish. Changing variables back yields

$$\sigma^2/2=\int_0^\infty s^2 e^{-2s}(1-e^{-s})^{-2}ds=2\sum_{j\ge2}(j-1)/j^3.$$

In particular σ²=4[ζ(2)−ζ(3)].

## A larger constant from the same comparison

Write z=a+ib. The iid transform has logarithmic modulus σ²(a²−b²)/2+o(1). The Hölder bound for the error uses the real part a in both exponential moments and contributes at most (9+o(1))a²+o(1) to their logarithm. Therefore the relative error in the manuscript is bounded by

$$O(\sqrt{\log n}/\sqrt n)\exp\big[(9-\sigma^2/2)a^2+(\sigma^2/2)b^2+o(1)\big]$$

uniformly on the stated logarithmic disks. The Hölder denominator correction contributes O((log n)^(3/2) Hₙ/√n)=o(1), and the iid Taylor remainder is also uniform o(1). Since σ²≤9, the larger quadratic coefficient is 9−σ²/2. Thus every fixed positive c < 1/√(18−σ²) works. With the variance above this is approximately 0.2482. Using only 0≤σ²≤9 already proves every c < 1/√18.

## Scope and revision

The review assumes Wästlund’s published equation (41) and Theorem 8 identify the matching-cost law. It verifies the subsequent queue and square calculations as mathematics. A machine-checked bridge from the registered Lean integral to this recurrence remains open.

- `analytic/square-growing-disk.md` SHA-256 `669372ec08ba45e2ecd7abd45fa97f2c9aff260cfbd2d301ee6ce50253d35499`.
- `analytic/variance-and-logconcavity.md` SHA-256 `6687dc864c42b49996108be5ecb7b229884abdca4f2399f49e3cb520df3cbed5`.
- `analytic/rectangular-disk.md` SHA-256 `0d1bfb735b26a5d852af2d186fbaa6fb6e135e18260ae7a1be7c126f4ca23ba5`.
- `queue/derivation.md` SHA-256 `7eee953900c828a1251ddb31faf832542eaa38adf6a363219565f41feb2d59cc`.
