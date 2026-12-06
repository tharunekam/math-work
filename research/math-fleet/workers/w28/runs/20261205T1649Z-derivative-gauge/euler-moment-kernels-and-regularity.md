# Euler-product moments, Christoffel functions, and a spectral test for the derivative

Let μ be the ordinary Euler-ratio law on [0,1]. Its moments are a_j=∏_p[1+((1−1/p)^j−1)/p], including a₀=1. Put G_n=(a_{i+j})_{0≤i,j<n}, D_n=det G_n, v_n(z)=(1,z,…,z^(n−1))ᵀ and K_n(z,w)=v_n(z)ᵀG_n^(−1)overline(v_n(w)). The matrix is positive definite since the support is [0,1]. These kernels are the Christoffel–Darboux kernels of μ by Gram inversion.

The Euler-product determinants satisfy D_n^(1/n²)→1/4. The normalized zero-counting measures of the orthogonal polynomials and K_n(t,t)dμ(t)/n both tend weakly to dt/[π sqrt(t(1−t))]. Moreover for each compact J⊂(0,1),

sup_{x∈J} K_n(x,x) ≪_J n (log(2n))^6.

An actual finite positive derivative has the exact test below. Global arcsine asymptotics alone do not decide the existence of a point satisfying it.

## Regularity and local evaluation

We use the W28 result every-window-lower-bound.md: every interval of small length h within a fixed compact interior interval has μ-mass ≫h/(log(1/h))^6. Fix I=[δ,1−δ], 0<δ<1/2. A degree-n polynomial P of supremum S on I stays ≥S/2 in absolute value on some interval of length ≫_δ n^(−2) in I, by Markov's inequality. Thus S≤C_δ n(log(2n))³ ||P||_(L²μ).

For an arbitrary monic P the Chebyshev minimax formula gives S≥2(|I|/4)^n for n≥1. If h_n is the smallest L²(μ) norm of a monic degree-n polynomial, we obtain liminf h_n^(1/n)≥|I|/4. Monic Chebyshev polynomials on [0,1] give h_n≤2(1/4)^n. Letting δ↓0 proves Stahl–Totik regularity. Gram–Schmidt gives D_n=∏_{j=0}^{n−1} h_j², hence the stated determinant limit. The standard real-line zero-counting theorem for regular measures and Simon's comparison with the CD-kernel measures imply the two weak limits. [Simon, Weak convergence of CD kernels and applications](https://arxiv.org/abs/0707.2578).

We also obtain the global bound ||P||_∞,[0,1]≤exp(o(n)) ||P||_(L²μ) uniformly among degree ≤n polynomials. Chebyshev extrapolation from I gives a factor at most exp(n arcosh(1/(1−2δ))) for real polynomials; the same bound holds for a complex polynomial by taking the real part after rotation at the point being estimated. Combine the preceding polynomial bound on I and then let δ↓0.

For x∈J choose a real extremizer P for the norm of evaluation at x in polynomials of degree <n, with ||P||_(L²μ)=1 and |P(x)|=sqrt(K_n(x,x))≥1. Multiply by (1−(t−x)²)^n to obtain Q of degree ≤3n. For a fixed compact J' whose interior contains J, on [0,1] outside J' the multiplier is at most exp(−c_J n). The global subexponential bound on P shows Q attains its full supremum inside J' for large n. On a slightly larger interior interval Bernstein's inequality bounds |Q′| by C_J n||Q||_∞,[0,1]. The modulus is therefore at least half its supremum on an interior interval of length c_J/n. Since ||Q||_(L²μ)≤1, the every-window lower bound yields K_n(x,x)≤||Q||_∞²≪_J n(log(2n))^6.

## The exact derivative test

Eichinger, Lukić and Woracek, Theorem 1.1, applies since μ is compactly supported, has infinite support and is moment-determinate. For x∈(0,1) and d>0, F′(x)=d is equivalent to the conjunction of

K_(n+1)(x,x)/K_n(x,x) → 1

and, locally uniformly for z,w complex,

K_n(x+z/(d K_n(x,x)), x+w/(d K_n(x,x))) / K_n(x,x) → sinc(π(z−overline(w))),    sinc(u)=sin(u)/u.

This uses both parts of the discrete-kernel theorem. [Eichinger, Lukić and Woracek, Necessary and sufficient conditions for universality limits, Theorem 1.1](https://doi.org/10.1007/s00222-026-01460-2).

Write K=K_n(x,x), v=v_n(x), v′=v_n′(x), v″=v_n″(x), and G=G_n. Taking complex derivatives in the local uniform limit gives

(v′ᵀG^(−1)v)/(d K²)→0,
(v′ᵀG^(−1)v′)/(d² K³)→π²/3,
(v″ᵀG^(−1)v)/(d² K³)→−π²/3.

Consequently the only possible d>0 is the limit of sqrt(3 v′ᵀG^(−1)v′/(π² K³)); failure to converge to a finite strictly positive value excludes such a derivative. Further slope-free necessary conditions include (v″ᵀG^(−1)v)/(v′ᵀG^(−1)v′)→−1 and (v′ᵀG^(−1)v)²/(K v′ᵀG^(−1)v′)→0. If the slope estimator converges to a strictly positive number, using its nth value in place of d in the full kernel criterion is equivalent by continuity and locally uniform convergence. The classical clock consequence says neighboring zeros in the interior near x then have spacing asymptotic to 1/[d K_n(x,x)]. A single finite determinant computation cannot certify these limits.
