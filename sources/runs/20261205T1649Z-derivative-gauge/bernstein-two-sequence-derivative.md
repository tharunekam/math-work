# Two scalar Euler moment tests for a positive derivative

Let X be the limiting totient ratio, F its distribution function, and 0<x<1. Define a_0=1 and for integers j≥1

    a_j = ∏_p (1 + ((1−1/p)^j−1)/p).

Each a_j is the j-th moment of X by independence and dominated convergence. Define the nonnegative quantities

    b(n,k) = binom(n,k) Σ_{i=0}^{n−k} (−1)^i binom(n−k,i) a_(k+i).

Put k=floor(nx). For every finite d≥0 the two-sided derivative F′(x)=d exists if and only if both of the following limits hold:

    (n+1) b(n,k) → d,
    √n (n+1) [b(n,k+1) − b(n,k)] → 0.

The first limit alone is equivalent to μ([x−h,x+h])/(2h)→d. The second tests the odd part of the local mass. It suffices to take n along any increasing integer sequence with consecutive terms having ratio →1. At x=3/4 the two required indices may therefore be taken as 3m and 3m+1 in row n=4m.

## Binomial localization

Let μ be the law of X, let v=x(1−x), h_n=n^(−1/2), and write K_(n,k)(z)=(n+1)binom(n,k)z^k(1−z)^(n−k). Integrating K against μ gives the first scalar. With z=x+h_n u, the functions h_n K_(n,k)(z) converge uniformly on compact u-intervals to the normal density φ_v(u) of variance v. This follows from Stirling's formula about k/n=x+O(1/n). The kernels obey a uniform Gaussian bound C_x exp(−c_x u²) on their support: the binomial probability equals its value at k/n times exp(−nD(k/n || z)), and D(a||z)≥2(a−z)² by convexity in the first variable and its second derivative 1/[a(1−a)]≥4.

For the second scalar use

    K_(n,k+1)−K_(n,k) = K_(n,k) [(n+1)z−(k+1)]/[(k+1)(1−z)].

Consequently h_n√n(K_(n,k+1)−K_(n,k))(x+h_n u)→(u/v)φ_v(u) locally uniformly. The absolute bound C_x(1+|u|)exp(−c_xu²) holds uniformly up to the endpoints. To see this without dividing by a small 1−z, use K_(n,k)(z)/(1−z)=(n+1)K_(n−1,k)(z)/(n−k) and the same Gaussian estimate one row earlier. All statements concern n sufficiently large, so k<n−1.

If F′(x)=d then the measures ν_h(A)=μ(x+hA)/h converge vaguely to d du and satisfy a linear upper bound on balls about the origin at all sufficiently small physical radii. The Gaussian estimates allow testing their limits against the two kernels, by summing dyadic annuli; mass beyond any fixed small physical radius is exponentially suppressed despite the factor 1/h. The limiting integrals are d and zero.

## Recovering both sides

Conversely, boundedness of the first scalar implies μ([x−h_n,x+h_n])≤C h_n, since K_(n,k)≥c/h_n there. Interpolation between consecutive h_n gives the linear bound at every small radius. Given any sequence h→0 take a subsequential vague limit ν of ν_h; such limits exist by local boundedness, have at most linear mass growth and have no atom at zero. For every fixed t>0 choose indices n with h_n/h→t. Thus the two asserted convergences imply

    ∫ t⁻¹ φ_v(u/t) dν(u)=d,
    ∫ t⁻¹ [u/(t v)]φ_v(u/t) dν(u)=0.

The same Gaussian bounds justify these integrations for each t. All t may be treated with the same ν, since the scalar hypotheses hold throughout the original sequence of n and vague convergence persists under sampling dilations.

Let ν_+ and ν_- denote the positive and reflected negative restrictions on (0,∞). By varying t in the first identity, the Laplace transforms under r↦r² of ν_++ν_- and 2d dr coincide at all positive parameters. Uniqueness of the Laplace transform gives ν_++ν_-=2d dr. The second identity likewise gives r(ν_+−ν_-)=0 and hence ν_+=ν_-=d dr. Laplace uniqueness here requires only local finiteness and exponential integrability after the squared-radius pushforward; alternatively tilt by e^(−r²) and approximate continuous functions using polynomials in e^(−r²). Every tangent is thus d du, which yields both ordinary one-sided difference quotients. With just the first scalar the same proof identifies only the sum, exactly characterizing the symmetric derivative. Conversely a symmetric derivative suffices for convergence of the first scalar by the same even Gaussian limit.

## Positive arithmetic evaluation

The alternating expression for b can lose precision. For a finite prime cutoff use n independently thinned particles sharing the Euler prime bits. Start with all n surviving. At p, leave the count J unchanged with probability 1−1/p. With probability 1/p replace it by a binomial variable of parameters J and 1−1/p. Given the marked primes the final survivor count is binomial of parameters n and R_P. Thus ordinary transition probabilities with nonnegative terms give all b_P(n,k). Coupling to the full product, the chance any of the n particles is lost after P is at most n Σ_{p>P}1/p²≤n/P for integer P. This bounds every bin error in total variation. In particular taking P/n^(5/2)→∞ makes both scaled errors vanish. For fixed accuracy and growing n all required prime cutoffs are polynomial. Stronger tail bounds can be obtained from the derivative norms of the two Bernstein polynomials.

This is a necessary and sufficient arithmetic criterion at every fixed interior centre. An evaluation of its two infinite limiting sequences at even one centre with d>0 would refute the Erdős assertion. Finite arithmetic data do not settle either limit.

## Finite enclosures at three quarters

The positive recursion in arithmetic/bernstein-two-sequence.js calculates seven square rows n=16 through 256. Scale all lower mass bounds by 10^24 and round downward at each update. For p≤n use exact integer binomial coefficients and probability numerators. For p>n use the recurrence for j surviving particles with zero losses, followed by the ratio (j−l+1)/[l(p−1)] for the l-th loss. These nonnegative recurrences preserve lower bounds. The missing total scaled mass gives a joint allowance for each bin or signed adjacent-bin difference. Independent exact enumeration of all 32 marked supports through prime 11 verifies every bin in regression rows 4 and 8.

For the infinite tail use E|R_P−X|≤Σ_{p>P}1/p², summed with upward rounding through 32P and bounded beyond by 1/(32P). To bound the two polynomial Lipschitz constants, degree-elevate their derivatives into the positive Bernstein basis of degree 3n. Writing B_(n,k) for the usual, unnormalized binomial basis, the derivative of K_(n,k) is n(n+1)(B_(n−1,k−1)−B_(n−1,k)). The derivative of √n(K_(n,k+1)−K_(n,k)) uses n(n+1)√n times 2B_(n−1,k)−B_(n−1,k+1)−B_(n−1,k−1). In the elevated basis the contribution of B_(n−1,r) to coefficient i is binom(n−1,r)binom(2n+1,i−r)/binom(3n,i). Each derivative is bounded in absolute value by its largest absolute elevated coefficient; all reported bounds round upward. Multiplying by the tail first-moment bound produces valid two-sided enclosures for the infinite law.

For example the normalized odd test lies between −0.320276 and −0.319540 at n=16 and between 0.485481 and 0.496071 at n=256. These are values at two finite resolutions; the sign change does not determine a limiting derivative. From this run directory execute `node arithmetic/bernstein-two-sequence.js` to reproduce the JSON receipt.
