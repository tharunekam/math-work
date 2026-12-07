# A logarithmic differentiability rate fixes the bulk spectral scale

Let μ be the Euler-ratio law and K_n its Christoffel–Darboux kernel. If x∈(0,1), d>0, and

F(x+t)=F(x)+dt+o(|t|/log log(1/|t|))    (t→0 from either side),

then, with s_x=sqrt(x(1−x)),

K_n(x,x)/n → 1/(π d s_x).

Consequently the sine-kernel limit in euler-moment-kernels-and-regularity.md occurs with scale n/(πs_x), and adjacent zeros of its real degree-n orthogonal polynomials next to x have spacing asymptotic to πs_x/n. The slope-free Euler moment obstruction becomes

3 x(1−x) [v_n′(x)ᵀ G_n^(−1) v_n′(x)]/[n² K_n(x,x)] → 1.

Only the stronger differentiability condition is assumed in this result; the original derivative question permits arbitrary convergence rates.

## Upper bound for the Christoffel function

Set λ_n=1/K_n(x,x), the smallest ∫|P|²dμ with deg P<n and P(x)=1. Normalize the arcsine CD kernel at x to get such a trial polynomial. Explicitly set θ(t)=arccos(2t−1), θ₀=θ(x), and use the reproducing kernel for the functions 1, sqrt(2)cos(jθ), 1≤j<n. Divide its t,x value by its x,x value, which is n+O_x(1). The Dirichlet-kernel formula shows its value at x+u/n tends locally uniformly to sinc(u/s_x), and its magnitude is O_x(min(1,1/(n|t−x|))). For the ordinary finite derivative, n μ(x+du/n) tends vaguely to d du. The contribution of n|t−x|>A to the scaled squared integral is O_x(1/A)+o(1) from μ([x−t,x+t])≪t near zero and the kernel bound. Thus limsup nλ_n≤d∫_R sinc²(u/s_x)du=π d s_x.

## Localization of an extremizer

Let P_n be a real extremizer with P_n(x)=1. The previous bound and the compact CD estimate K_n(t,t)≪_J n(log n)^6 from euler-moment-kernels-and-regularity.md give |P_n(t)|≪_J(log n)³ for t in any fixed compact interior interval J. The global bound in that note gives ||P_n||_∞,[0,1]≤exp(o(n)).

Fix 0<ε<1/4 and a compact J with x in its interior. Put

B_m(t)= [V_m(θ(t)−θ₀)+V_m(θ(t)+θ₀)]/[1+V_m(2θ₀)],
V_m(u)=[sin(mu/2)/(m sin(u/2))]².

The sum is even in θ, so B_m is an algebraic polynomial of degree ≤m−1, with B_m(x)=1. The second summand is O_x(m^(−2)) uniformly on the full interval and the first is at most 1. Hence 0≤B_m≤1+C_x/m². For some fixed A_x, |t−x|≥A_x/m implies B_m(t)≤1/2 for all large m, by the Fejér kernel bound. Let k=ceil(10 log log n), m=floor(εn/k), and define

Q_n(t)=P_n(t) B_m(t)^k [1−(t−x)²]^floor(εn).

Then Q_n(x)=1, deg Q_n≤(1+2ε)n, and ∫|Q_n|²dμ≤(1+o(1))λ_n since (1+C_x/m²)^k→1. Outside J the last factor kills the global subexponential bound. Inside J but at distance ≥A_x/m, the bound O((log n)^3 2^(−k)) tends to zero. Thus the full supremum S_n=||Q_n||_∞,[0,1] occurs within C_(x,ε)(log log n)/n of x.

Bernstein's inequality gives |Q_n′|≤C_(x,ε)n S_n on a fixed interior neighborhood of every such maximizer. There is an interval of length c_(x,ε)/n near that maximizer on which |Q_n|≥S_n/2. At both endpoints the differentiability remainder is o(1/n), uniformly because their distances to x are O((log log n)/n). Therefore that interval has μ-mass at least c′_(x,ε,d)/n. It follows from ∫|Q_n|²dμ≪1/n that S_n stays bounded independently of n.

## The entire-function limit

Take a subsequence realizing liminf nλ_n. The Bernstein–Walsh inequality on [0,1] and the bound on S_n show that Q_n(x+z/n) is locally uniformly bounded in the complex plane. More precisely the Green function of [0,1] at x+z/n is |Im z|/(n s_x)+O_(x,z)(n^(−2)) locally uniformly. This follows by expanding arccos(2z−1) at the real interior point. A subsequential locally uniform entire limit f has f(0)=1, is bounded on the real line, and satisfies |f(z)|≤C_(x,ε,d) exp((1+2ε)|Im z|/s_x).

The flat tangent gives liminf nλ_n≥d ∫|f(u)|²du, first using a nonnegative continuous compactly supported cutoff on the real axis and then increasing to 1. In particular f is square integrable. For a square-integrable entire function of exponential type σ, the Paley–Wiener theorem and Cauchy–Schwarz give ∫|f|²≥π|f(0)|²/σ (Fourier transform supported on [−σ,σ]). Taking σ=(1+2ε)/s_x yields liminf nλ_n≥π d s_x/(1+2ε). Send ε↓0 to match the upper bound. The two consequences follow from the sine-kernel and mixed derivative tests in the companion note.
