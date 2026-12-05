# Necessary finite counts at the smaller cutoff h^(−17/30)

Suppose the totient-ratio CDF has a finite positive ordinary derivative at an interior point x. Put y=−log x and D=xF′(x)>0. The law μ of minus the logarithm of the Euler product then has tangent D times Lebesgue measure at y. Write ν_Z for its prime prefix through p≤Z. Let I_h=y+h[A,B] for any fixed real A<B and w=B−A. Define Q_t(h)=ν_(h^(−t))(I_h)/(Dwh). Put a=30/43, the exponent in the [endpoint two-count criterion](../20261205T0610Z-fixed-power-prefix/fixed-power-half-window.md).

For every 1/2<b≤a one has

    liminf Q_b(h) ≥ 1 − log((2a−1)/(2b−1))/(2b),
    limsup Q_b(h) ≤ a/b.                                                  (1)

At b=17/30, the lower bound is 1−(15/17)log(255/86)>0. So every fixed left, right, or displaced interval at the scale h must contain mass comparable to its length from prefixes using only primes ≤h^(−17/30). The constants in (1) are independent of the chosen fixed interval. At b=3/5 the sharper range is [1−(5/6)log(85/43), 50/43]. This gives necessary bounds. The earlier exponent a retains the stronger conclusion of convergence to 1. All limits are as h decreases to zero.

## Cost of removing one range of primes

Fix 1/2<s<t<1 and put Y=h^(−s), Z=h^(−t), L=log(1/h). Use a_p=−log(1−1/p). Write p∈(Y,Z] for medium primes. In ν_Z(I_h), the contribution with at least one medium prime selected is at most

    ∑_(Y<p≤Z) (p−1)⁻¹ ν_Z(I_h−a_p).

Indeed, the event with p selected has mass p⁻¹ times the probability for the independent prefix omitting p, shifted by a_p. That prefix law is dominated by p/(p−1) times ν_Z. The sum is a union bound, including histories with arbitrarily many medium primes.

For a given prefix ordinate z, let u=y−z. A relevant p satisfies a_p∈[u+Ah,u+Bh]. Thus u lies between (1−o(1))/Z and (1+o(1))/Y. In particular u>0 and h/u→0 uniformly. The inverse p=(1−exp(−a_p))⁻¹ has derivative with absolute value (1+o(1))/u² throughout this interval. The candidate primes therefore lie in an interval of length (1+o(1))wh/u² and each (p−1)⁻¹=(1+o(1))u. The minimum window length tends to infinity as a positive power because s>1/2. The [short-interval Brun–Titchmarsh bound](https://doi.org/10.1112/S0025579300004708) bounds the number of primes in an interval of length H by (2+o(1))H/log H, uniformly in its initial point. Taking the full inverse window before clipping to (Y,Z] handles endpoints. Because log(h/u²)≥(2s−1)L+o(1), fixed w makes no change to the leading logarithm. The integrand in the sum is bounded by

    (2+o(1)) wh f(u),     f(u)=1/[u log(h/u²)].                           (2)

Only an upper bound on the coarse prefix density is needed to integrate (2). For u∈[(1−o(1))/Z,(1+o(1))/Y], put G_Z(u)=ν_Z([y−u,y]). The independent omitted tail T_Z≥0 has E T_Z≪1/(Z log Z), by summing O(1/p²) using Chebyshev's prime bound. With ε_Z=(log Z)^(−1/2),

    G_Z(u) Pr(T_Z≤ε_Z u) ≤ μ([y−u,y+ε_Z u]).

The probability tends to 1 uniformly by Markov. The right side is (D+o(1))u uniformly by differentiability at y, giving G_Z(u)≤(D+o(1))u. For small h, f is decreasing, since log(h/u²)>2. Stieltjes partial integration on [l,r] containing the full range yields

    ∫_[l,r] f dG_Z ≤ f(r)G_Z(r) + ∫_l^r (−f′)G_Z
                    ≤ (D+o(1))[l f(l)+∫_l^r f(u)du].

The dropped lower boundary is nonpositive even if the prefix has an atom at l. Choose l=(1−o(1))/Z and r=(1+o(1))/Y as supplied by the inverse window. Then lf(l)=O(1/L) and the integral equals (1/2)log((2t−1)/(2s−1))+o(1). This proves that the probability of arrivals in I_h using at least one medium prime is at most

    [D log((2t−1)/(2s−1))+o(1)]wh.                                      (3)

The same calculation for Y and Z bounded positive constant multiples of h^(−t) gives o(h), since lf(l)=O(1/L) and the logarithmic integral is O(1/L).

## Summing the losses

The probability of selecting no medium prime is P₀=∏_(Y<p≤Z)(1−1/p)→s/t by Mertens' theorem. Its full contribution is exactly P₀ν_Y(I_h). For t=a the preceding two-count result gives Q_a(h)→1. For clarity, the half-window criterion at scale λh uses cutoff (λh)^(−a) for fixed λ>0. Changing that cutoff by the fixed factor λᵃ changes the arrival contribution by o(h) using the last observation of (3); its no-selection factor tends to 1. Subtract the resulting left and right cumulative limits to get every fixed displaced interval. Closed or half-open boundaries give the same limit by bounding an endpoint between counts at fixed nearby offsets and then shrinking their separation.

With l_s=liminf Q_s and U_s=limsup Q_s, (3) and the no-selection identity give

    s l_s ≥ t l_t − t log((2t−1)/(2s−1)),
    s U_s ≤ t U_t.

The upper inequality bounds all the quantities below a by comparison with Q_a. Apply the lower inequality successively over any finite partition of [b,a]. As its mesh tends to zero, the sum of the losses tends to

    ∫_b^a 2t/(2t−1) dt = a−b + (1/2)log((2a−1)/(2b−1)).

This proves both parts of (1). At b=17/30 the strict positivity follows already from the fourth-degree Taylor lower bound for exp(17/15)>255/86. At s=1/2 the prime windows cease to grow, and this specific sieve argument supplies no such inference. No claim of a finite positive derivative or of its impossibility is made.