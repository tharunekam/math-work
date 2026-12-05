# A logarithmic coefficient in the unconditional interval upper estimate

Let m=|A| for any strong B₃ set A⊆[1,N]. Let c be the least quartic Fourier energy of a probability on I=[−1/2,1/2]. The Fourier convention is exp(−2πitx); all logarithms in this note are natural. Uniformly over these sets,

    limsup_{N→∞} [m−(2N/c)^(1/3)]/log N
        ≤ (2/(9c)) sqrt(8c/(3π²)) < 0.153.

The assertion also applies to m=f(N,3). It makes the additive logarithmic term from RESEARCH_MODULAR_SQUARE_ROOT_LOG_RATE.md quantitative; the leading constant exceeds one. For numerical orientation, the published 128-digit bound c≈0.5746396071515195927 gives a leading cardinality constant about 1.51546116978632 and a right-hand side about 0.152378678. This is a written research proof, not a kernel verification of the quoted numerical lower bound for c.

## A Mellin estimate for the scalar minimizer

Let γ minimize I₄(μ)=∫|μ̂(t)|⁴dt among probabilities supported on I, and put G=γ̂. Existence follows by weak compactness and Fatou; the density and measure infima agree by a small contraction and smoothing. Write B(t)=sin(πt)/(πt) with B(0)=1, and K(h)=∫|G(t)|²|B(ht)|²dt for h>0.

For any h>0 let X have law γ and let D take ±1/2 equiprobably and independently. The probability law of (X+hD)/(1+h) is supported on I. Rescaling the Fourier integral in its minimality inequality yields

    ∫ |G(t)|⁴ [1−cos⁴(πht)]dt ≤ ch/(1+h).

The nonnegative Mellin kernel has integral

    C=∫₀^∞ [1−cos⁴(πv)]dv/v² = 3π²/4.

Indeed 1−cos⁴x=(1−cos(2x))/2+(1−cos(4x))/8, and ∫₀^∞(1−cos(av))dv/v²=π|a|/2. Integrating the preceding variational inequality against dh/h² from 1/T to 1 gives an upper bound c log T. For fixed 0<a<b and b≤|t|≤aT the scaled interval [|t|/T,|t|] contains [a,b]. Tonelli and substitution therefore give

    C(a,b) ∫_{b≤|t|≤aT} |t| |G(t)|⁴dt ≤ c log T,

where C(a,b) restricts the Mellin integral to [a,b]. Set T=R/a, divide by log R and take limsup. Bounded frequencies have finite contribution since |G|≤1. Sending a↓0 and b↑∞ gives a limsup bound c/C for the logarithmically normalized integral of |t||G|⁴ on [1,R] in absolute frequency. Cauchy–Schwarz with weight 1/|t| now gives

    limsup_{R→∞} ∫_{|t|≤R}|G(t)|²dt / log R ≤ b_c := sqrt(2c/C).

The same ceiling holds for K(h)/log(1/h) as h↓0. For completeness the omitted high-frequency tail of K(h) is bounded uniformly. Repeat the variational argument with uniform interval noise in place of D. Taking h=1/R and using 1−|B(t/R)|⁴≥1−π⁻⁴ when |t|≥R gives ∫_{|t|≥R}|G|⁴=O(1/R). Thus the two-sided annulus R≤|t|≤2R has ∫|G|²=O(1). On the annuli above 1/h, the multiplier |B(ht)|² decays at least as the square of the inverse dyadic scale.

## Retaining the coefficient of the diagonal term

Take integer H≥1, L=N−1+H and h=H/L. Smooth the unweighted empirical probability uniformly on intervals of length H and then move and rescale its real support to I; call the result f. Set e=I₄(f)−c. The finite signed-triple count, the fourth-power stability inequality and scaled Plancherel from the companion square-root/log proof (q=1) read

    (c+e)m³ ≤ 2L + 2m(m−1) ∫ |f̂(t)|² |B(ht)|² dt,
    ∫ |f̂−G|⁴ ≤ 3e.

For ε>0 split f̂=G+(f̂−G) and use |a+b|²≤(1+ε)|a|²+(1+1/ε)|b|². Cauchy–Schwarz and ∫|B(ht)|⁴=2/(3h) give a remainder integral ≤sqrt(2e/h). With m≥1 complete the square in sqrt(e), obtaining the finite inequality

    c m³ ≤ 2L+2(1+ε)m²K(h)+2m(1+1/ε)²/h.

Let M=(2N/c)^(1/3). It suffices to consider sequences with m≥M. The preceding established uniform O(log N) estimate implies m/M→1 along these sequences. Choose ε=(log N)^(-1/4) and H=ceil(sqrt(Nm)(log N)^(1/4)). Then h=N^(−1/3+o(1)); both 2(L−N) and 2m(1+1/ε)²/h are O(m²(log N)^(1/4)), hence o(m²log N). Also limsup K(h)/log N≤b_c/3. Subtract 2N=c M³ and factor the difference of cubes. Since m²/(m²+mM+M²)→1/3, this yields 2b_c/(9c) as claimed. The strict numerical inequality <0.153 requires only c≥0.5746 and π>3.1415. The finer decimal for c is from A. Rechnitzer, *The first 128 digits of an autoconvolution inequality*, arXiv:2602.07292, Theorem 1.
