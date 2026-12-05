# Critical local dimension in the recurrent signed-cap countermodel

The measure in [CriticalSignedConvolutionModel.md](CriticalSignedConvolutionModel.md) can have local Hausdorff dimension exactly 2/3 on every positive shell, while its 2/3-Riesz energy remains locally finite. With any A>3 one can take shell probabilities with interval mass bounded above by
\[
              C r^{2/3}(1+\log(1/r))^{-A}\qquad(0<r<1).
\]
This rate is also a lower bound up to a positive constant on balls centered on the shell support for sufficiently small r. The entire half-line measure still has positive, finite two-sided cubic-root growth, exact discrete dilation recurrence, bounded densities for both ordinary and signed triple convolutions, and quantitative exclusion of positive b=c+e from its support. This identifies an endpoint limitation of arguments using the local dimension or the finite critical energy of a putative B₃ tangent.

## A shell at the dimension endpoint

Set L=4096 and choose an integer c>2A+2. Let
\[
 h_n=\lfloor A\log_2(n+c)\rfloor-\lfloor A\log_2 c\rfloor .
\]
Its successive increments are zero or one. At the nth level retain 256 children if h_n−h_{n−1}=0 and 512 otherwise. In each surviving parent choose an independent uniformly random residue modulo 16 or 8, respectively, and retain exactly the children of that residue. The total number of level-n intervals is
\[
       P_n=256^n 2^{h_n}\asymp L^{2n/3}(1+n)^A.
\]
Give each mass 1/P_n, obtaining a limiting probability ρ. Distinct points first splitting at level m have difference in absolute value between 7L^(−m) and 4089L^(−m), since their first nonshared digit differs by 8,…,4088 in the larger child family and by 16,…,4080 in the smaller. Thus the signed support geometry of the earlier construction is preserved.

For L^(−n)≤r<L^(1−n), a ball meets at most 2L+2 grid cells of level n and a ball centered on the support contains the entire mass of at least one such cell. This gives the stated logarithmic two-sided ball bounds. The support dimension equals 2/3 by the ball bound and the level covers; every site of the support has that local dimension. In particular the layer-cake estimate for the critical energy is controlled near zero by a constant times the convergent integral of dr/[r(log(1/r))^A].

## Endpoint Fourier estimate on the grid

This is the random-digit martingale method of [Shmerkin, Theorem 2.1](https://arxiv.org/pdf/1510.07596), with its logarithmic factors retained. Let ρ_n distribute its mass uniformly on the level-n intervals and set Δ_n=ρ_{n+1}−ρ_n. Conditional on the first n levels, each integer Fourier coefficient of Δ_n is a sum of P_n independent, centered complex variables with modulus at most 2/P_n. Hence Hoeffding's inequality bounds its tail at t by 4exp(−c₀P_nt²) for an absolute c₀>0. Use t=C√((n+1)/P_n) and union-bound over the at most 2L^(n+1)+1 integer frequencies |k|≤L^(n+1). Choosing C large makes the failure probabilities summable, so almost surely all these bounds hold for all n with a fixed finite realization-dependent constant.

The signed density Δ_n is constant on cells of the uniform mesh of length 1/W, W=L^(n+1). For k nonzero and m congruent to k modulo W with |m|≤W/2, its Fourier coefficient is exactly (m/k) times the one at m when m≠0: integrate the exponential on each cell and use periodicity of the finite Fourier sum. At nonzero multiples of W the coefficient vanishes. Therefore
\[
 |\widehat{\Delta_n}(k)|\le C\sqrt{(n+1)/P_n}\min(1,W/|k|).
\]
Summing below and above n=floor(log_L|k|) gives
\[
     |\widehat\rho(k)|\le C(1+|k|)^{-1/3}
                   (1+\log(1+|k|))^{-B},\qquad B=(A-1)/2>1 .
\]
Indeed the terms before the split grow geometrically, up to a polynomial factor, and after the split decay geometrically. The initial uniform grid measure has zero nonzero integer Fourier coefficients. For a real-frequency shell, restrict to one surviving closed basic interval strictly inside (0,1): a smooth periodic cutoff can equal one on that interval and zero on every other surviving cell at its level because they are separated. Renormalization preserves the asserted ball bounds at small scales. The Fourier-coefficient convolution argument in the earlier note transfers the logarithmic decay to all real frequencies. Translate this probability by 2, obtaining ν supported on K⊂[2,3].

## The triple-shell estimate with logarithmic decay

As before set r_j=L^j and μ_j=r_j^(1/3)(D_{r_j})_*ν. For j≥k≥l put p=j−l and m=k−l. The density of any signed or positive convolution of these three shells satisfies
\[
     \|f_{jkl}\|_\infty\le C(1+p)^{-B}(1+m)^{-B}.
\]
To see this, change Fourier variables to y=r_l ξ. The prefactor is L^((p+m)/3). Bound the two large-scale power factors by L^(−(p+m)/3)|y|^(−2/3). For |y|≥1 the remaining power factor gives |y|^(−1/3); the two large logarithmic factors give (1+p)^(−B)(1+m)^(−B), and the last logarithm makes the |y|^(−1) tail integrable since B>1. On |y|<1 the residual power bound is |y|^(−2/3). Its integral up to L^(−p/2) is O(L^(−p/6)), which absorbs both desired polynomial factors. From L^(−p/2) to L^(−m/2) the first logarithm gives (1+p)^(−B) and the remaining integral is O(L^(−m/6)). From L^(−m/2) to 1 both target logarithms are available. These four bounds prove the claim.

For fixed nonzero output s and p>m the largest shell is unique, so its scale satisfies r_j≤|s|≤9r_j. At most one integer j is possible since L>9. The sum over p>m≥0 converges by B>1. For p=m the two largest scales are equal; the robust signed gap gives r_l≤|s|≤9r_j and hence at most p+2 placements. The resulting bound is the convergent series Σ_p(p+2)(1+p)^(−2B). Permuting the three shells costs at most a factor six. This proves bounded convolution densities for μ=Σ_j μ_j, including almost everywhere at zero by the same no-atom argument. Exact scaling and cubic-root growth are unchanged by the branching schedule inside the common shell, because the construction dilates the same fixed ν on every annulus.
