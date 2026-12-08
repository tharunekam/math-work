# A one-degree reduction at the real Fourier fourth-moment threshold

For a real original color function on an interval in an odd prime group, an explicit part of the large-cube regime passes directly to the next lower uniformity norm. This uses the two opposite nonzero frequencies, the actual interval support, and the two actual color values. It does not replace the heavy-frequency model in the complementary regime.

## Exact inequality

Let G be the additive group of order p, p odd prime. All expectations and Fourier transforms are normalized. Let I consist of M consecutive residues, θ=M/p, and let F be real, supported on I. For s≥2 write C_s(f)=‖f‖_{U^s}^{2^s} (C_1(f)=|E f|²), D=2^{s−1}, and τ=‖F‖∞. Set
```
λ = (M/p + sin(π M/p)/(p sin(π/p)))/2 .
```
Then
```
C_s(F) ≤ λ C_{s−1}(F²) + (1−λ) τ^D C_{s−1}(F).           (1)
```
For arbitrary bounded real F without a prescribed interval, λ=1/2 works, also recovering (1) with I=G. At M=1 one has λ=θ. For 2≤M<p, λ<θ. The coefficient λ is exactly the maximum possible quotient |hat g(k)|² / E g² for a real g supported on I and k≠0.

Fix s−2 true shifts and put g=Δ_h F, with the empty derivative equal to F. Let v=E g² and z=|E g|². The fourth-moment identity and the last-shift bijection give
```
C_s(F)=E_h ∑_k |hat g(k)|⁴,  C_{s−1}(F)=E_h z,  C_{s−1}(F²)=E_h v².
```
In particular the average squared zero coefficients of the (s−1)-derivatives IS the original C_s. Seeking zero among the (s−2)-derivatives is a genuine drop in degree.

For k≠0 rotate the complex plane so that |hat g(k)|=E g(x) cos(2πkx/p+u) for some u. Cauchy–Schwarz on I and the double-angle identity give
```
|hat g(k)|² ≤ v [θ+|hat 1_I(2k)|]/2 .
```
The exact maximum of |hat 1_I(j)| over j≠0 is sin(πM/p)/(p sin(π/p)). Indeed among all subsets of M distinct p-th roots, rotating the resultant and choosing the M greatest projections gives M consecutive roots (a tie can be resolved to give an interval); their sum has this magnitude. The bound is attained by j=1 and some k with 2k=1, taking g equal on I to the maximizing rotated cosine and zero off it. For I=G the same assertion follows by orthogonality. If g=0 the bound is immediate.

Parseval and 0≤z≤v now yield
```
∑_k |hat g(k)|⁴ ≤ z² + λ v(v−z) ≤ λ v² + (1−λ)z² .
```
Since |g|≤τ^{D/2}, we have z²≤τ^D z. Averaging proves (1). There is a sharper local version with z² retained and λ replaced at each h by (|I_h|/p+max_{k≠0}|hat 1_{I_h}(2k)|)/2 for the genuine cube intersection I_h. All the h-dependent terms remain inside the expectation.

## The original balanced two-color function

For F=1_R−δ1_I, R⊆I with |R|=δM, put u=‖F‖_{U^{s−1}}, v_I=‖1_I‖_{U^{s−1}}, b=δ(1−δ), a=|1−2δ|. Now τ can be taken as max(δ,1−δ) and the pointwise identity F²=(1−2δ)F+b1_I yields
```
C_s(F) ≤ λ(a u+b v_I)^D + (1−λ)(τ u)^D .                 (2)
```
The triangle inequality also holds at s−1=1, where this is the seminorm |mean|. In particular if ‖F‖_{U^s}≥η and η^{2D}>λ(b v_I)^D, the next lower norm has an effective positive lower bound: take the unique positive root of equality on the right in (2). A convenient closed bound is
```
u ≥ max(0, [η² − λ^{1/D} b v_I] /
                [λ^{1/D}a + (1−λ)^{1/D} τ]).
```
This follows by taking D-th roots and the scalar inequality (x^D+y^D)^{1/D}≤x+y. When δ=1/2 the sharper explicit bound is u≥τ⁻¹[(η^{2D}−λ(bv_I)^D)/(1−λ)]_+^{1/D}. Each positive lower bound is suitable as input to the existing lower-order signed partition theorem or another application of (2) at its new threshold. For s=2, balance gives u=0, leaving a concrete cap on U².

## Relation to the published local inverse

Gowers, *A new proof of Szemerédi's theorem* (GAFA 11, 2001), §17, especially Proposition 17.2 and its k-derivative identity (pp. 578–579), converts a structured selected frequency of k-derivatives into the (k+1)-cube of an appropriate polynomial twist. Substitution of frequency zero in that identity simply returns the (k+1)-cube of its input. Equation (1) gives an actual reduction when the displayed threshold is crossed. No conclusion on all k at arbitrary η follows from this threshold alone.
