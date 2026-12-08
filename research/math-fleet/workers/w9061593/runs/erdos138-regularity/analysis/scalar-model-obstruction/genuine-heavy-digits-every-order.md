# Genuine heavy Fourier digits in every derivative order

Fix an even N≥8. Choose a prime 36N²<p<72N². Write M=6N and e_p(x)=exp(2πix/p). The sets and all frequencies below live in the same prime cyclic group. The final input is one real function f:F_p→[0,1], fixed for all derivative orders. Let V={a+Mb:0≤a,b<2N} and take eligible first increments h=u+Mv with 0≤u<N, N/2≤v<N. Thus there are N²/2 eligible first increments. Write k(h)=v, using the usual least nonnegative representative and division by M. The earlier multiset calculation proves that k is a sixth-Freiman map on that domain and on every restriction.

## A real, nonnegative input

On V put W(a+Mb)=e_p((M/2)b²), and put W=0 outside V. Define C=Re W, D=Im W. For a real function A write H_A(h,k)=p⁻¹ Σ_x A(x)A(x+h)e_p(−kx). The joint support of x and x+h in V is exactly the rectangular set 0≤a<2N−u, 0≤b<2N−v, with x=a+Mb. Low digits on addition are <3N<M and the largest raw translated site is <18N²+3N<p. Write A₀=2N−u, B₀=2N−v and T=(M/2)v². Then the identity cos α cos β+sin α sin β=cos(β−α) gives the exact formula

  H_C(h,v)+H_D(h,v) =
  [Σ_{a<A₀} e_p(−va)]/(2p) ·
  [B₀ e_p(T)+e_p(−T) Σ_{b<B₀} e_p(−2Mvb)].

The first factor's numerator has absolute value ≥A₀/2 because 0≤va<2N²<p/18 and each real part is at least 1/2. The geometric sum over b has magnitude ≤1/sin(2πMv/p)≤4, since 1/12<2Mv/p<1/3 and sin(π/12)>1/4. As B₀≥N and N≥8, this gives

  |H_C(h,v)+H_D(h,v)| ≥ N²/(8p).

Let V₀ be the indicator of V. The five bounded nonnegative functions consist of V₀ and (V₀±C)/2,(V₀±D)/2. For either A=C or D the pointwise product expansion gives

  H_A = 2H_{(V₀+A)/2} + 2H_{(V₀−A)/2} − H_{V₀}.

The combined expression has sum of absolute coefficients 10. Consequently each eligible h has some function in the five whose Fourier coefficient at the actual frequency k(h) has magnitude ≥N²/(80p)>1/5760. Pigeonholing fixes one f and a set T₁ of at least N²/10 first increments. Its density in F_p is ≥1/720. Each selected f is nonnegative everywhere and bounded by 1.

## Additional genuine independent increments

For a direction tuple h∈F_pⁿ let G_h(x)=∏_{ω∈{0,1}ⁿ} f(x+ω·h), the original real multiplicative cube derivative. For any frequency k, its normalized Fourier coefficient is denoted by a_h(k). Since G_h≥0, |a_h(k)|≤E_x G_h(x). Adding one independent direction gives exactly

  E_t a_(h,t)(k) = a_h(k) · E_x G_h(x).

If |a_h(k)|≥η, then E_t |a_(h,t)(k)|≥η². Every value is ≤1, so a proportion at least η²/2 of all t has |a_(h,t)(k)|≥η²/2. This uses the original input and genuine cube derivatives at every step.

Set η₁=1/5760, d₁=1/720, η_{n+1}=η_n²/2, d_{n+1}=d_n η_{n+1}. Starting with T₁ construct T_{n+1} by retaining these directions in each T_n fiber at the fixed frequency k(h₁). Then |T_n|≥d_n pⁿ and |a_h(k(h₁))|≥η_n for every h∈T_n. The input f and function k are independent of n. The squared Fourier norm convention gives the true threshold η_n². Changing the Fourier sign conjugates the coefficient, preserving its magnitude.

The selector K(h)=k(h₁) is separately sixth-Freiman on T_n. With other coordinates held fixed, a first-coordinate row is a restriction of the genuine digit set; in every remaining coordinate it is constant. Freezing the other n−1 coordinates makes any original scalar multiaffine polynomial affine in h₁. The exact incidence bound on the entire digit block therefore limits its agreement with K on T_n to N p^{n−1}, which is o(pⁿ) as N tends to infinity for every fixed n. Hence separate sixth-Freiman laws and genuine heavy Fourier coefficients of one bounded nonnegative input, at fixed positive densities and thresholds, do not imply agreement of positive ambient density with any single original scalar multiaffine polynomial. There is no claim here about a balanced coloring assumption absent from these hypotheses, any forced selection of the unique largest frequency, or the higher-rank physical-chart conclusion.
