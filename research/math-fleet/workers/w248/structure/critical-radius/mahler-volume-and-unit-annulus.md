# Mahler measure has exponent three and the unit-disk root count tracks the signed median

Let P_n(z)=Σg_d z^d be the actual four-generator signed sphere polynomial, N_n=P_n(1)=|SL₂(Z/n)|, and q_n the first median radius under uniform counting measure. All constants below are independent of the principal level n≥2. The multiplicative Mahler measure satisfies

    c N_n ≤ M(P_n) ≤ N_n,         log M(P_n)=3 log n+O(1).

Moreover there is b>0 such that for every radius e^(−b)≤r≤e^b both open and closed disk counts, including multiplicities, satisfy

    #{ζ : P_n(ζ)=0, |ζ|<r} = q_n+O(1),
    #{ζ : P_n(ζ)=0, |ζ|≤r} = q_n+O(1).

In particular an entire annulus around the unit circle contains only O(1) roots as n varies. The two estimates apply to noncyclotomic complex roots as well. The earlier absolute small-disk exclusions and the critical-scale families near 1/φ concern other radii. This improves the lower exponent .00021 in 8b78adfd8aa1824c5e5c07cf5ca5f4de52fa53cd to the exact exponent 3.

## Uniform exponential concentration gives a bounded Laurent polynomial

The congruence Cayley graphs are uniform expanders for the fixed symmetric S,T marking (Bourgain–Varjú, “Expansion in SL_d(ℤ/qℤ), q arbitrary”, arXiv:1006.3365, Theorem 1). Take λ>1 such that the closed neighborhood of any vertex set of size at most half the group has size at least λ times its size. The small exceptional levels may be handled by decreasing λ. For the distance D of a uniform group point from 1, iterating on balls up to the first median q, and on the complementary far tails from q+1, gives

    Pr(|D−q|≥k) ≤ λ^(−(k−1))   for k≥1.

Fix 0<2b<log λ and put F(z)=z^(−q)P_n(z)/N_n. On e^(−2b)≤|z|≤e^(2b),

    |F(z)| ≤ E exp(2b|D−q|) ≤ 1+(exp(2b)−1)/(1−exp(2b)/λ) = C.

Also F(1)=1 for every n. Thus M₀=log C bounds log|F| from above throughout this annulus.

## Two circles give a uniform bound on Jensen slopes

Set u(t)=(1/(2π))∫log|F(e^(t+iθ))|dθ. By Jensen's formula u is convex and its left and right derivatives are the open and closed disk root counts minus q. This identity holds also at root radii; the potential of each zero is the continuous piecewise affine function max(0,t−log|ζ|), up to a constant. In particular the logarithmic integrals exist even if roots lie on a boundary circle.

On the annulus −b<log|z|<b, let w_+,w_- be the harmonic measure densities at 1 on its two circles, with respect to normalized angular measure. Both are bounded below by a constant κ>0 depending only on b. For example lift to the strip and periodize its Poisson kernels. On either boundary the unwrapped density with respect to ordinary angular length is (4b)⁻¹ sech(πθ/(2b)). The nearest period then gives κ=(π/(2b))sech(π²/(2b)). Together the two harmonic measures have mass one.

Subharmonicity of log|F| at 1, where its value is zero, bounds the sum of harmonic-measure integrals of M₀−log|F| on both circles by M₀. The integrands are nonnegative. Thus u(−b),u(b)≥M₀−M₀/κ. One may first apply the inequality at circular boundaries avoiding the finitely many root radii and take limits; Jensen averages and the strip constant are continuous in b. By the upper bound u(±2b)≤M₀ and convexity, throughout [−b,b] both one-sided slopes of u lie in [−M₀/(κb),M₀/(κb)]. The two disk estimates and the annular root bound follow.

The same slope bound gives u(0)≥u(−b)−M₀/κ≥M₀−2M₀/κ. At t=0 the absolute value of the centering monomial is one, so u(0)=log M(P_n)−log N_n. It is at most zero by the triangle inequality on the unit circle. Finally (6/π²)n³≤N_n=n³∏_{p|n}(1−p⁻²)≤n³, proving the asserted exact logarithmic growth. This argument is fully uniform, including polynomials with roots at −1.

## Consequences for roots and ranks

Because the original constant term equals one, the sum of −log|ζ| over the roots strictly inside the unit disk is exactly log M(P_n). Their geometric mean radius is therefore exp(−(3 log n+O(1))/(q_n+O(1))). The signed integral Fibonacci bound gives q_n≥(3/log φ)log n−O(1). Along any subsequence on which q_n/log n tends to t, the mean inner radius tends to exp(−3/t). The number of inner roots and every global maximizing radius also differ by O(1), since expansion puts a fixed positive mass in a fixed-width window about q_n and exponentially small mass outside larger windows.

More generally the same concentration bound is stable under small fixed real exponential tilts: on any compact positive interval of log r inside (−log λ,log λ), log P_n(r)=log N_n+q_n log r+O(1). Indeed the centered tilted expectation is uniformly bounded above by the exponential moment, and is bounded below by a fixed central window of positive mass. These bounds concern actual signed sphere coefficients at every modulus. The unrestricted adjacent-sphere unimodality statement remains open.
