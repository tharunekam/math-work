# Gaussian systems and singular cubic Fourier fields

Consider a nonzero compact physical profile μ and the modulation-equivariant cubic Fourier field Z described in [PhysicalSixthDefectOperator.md](PhysicalSixthDefectOperator.md). For every nonzero f∈L²(μ), the joint second and fourth moments of its circularized real and imaginary parts are Gaussian, whereas

    E|Z(f)|⁶ ≤ 6||f||⁶ − ∫ |widehat(fμ)|⁶ < 6||f||⁶.

Strictness follows because the nonzero compact measure fμ has nonzero Fourier transform on an interval. Thus no Z(f) is circular complex Gaussian.

Suppose μ has a nonzero singular part and take f supported there, f≠0. Its stationary spectral measure is |f|²μ, by the exact covariance. On the canonical field space this is immediate from modulation equivariance. Both coordinate real projections have spectral types dominated by |f|²μ and its reflection, as follows by complexification; including an independent circular phase makes the real projections centered. Wick fourth gives E[(Re(e^(iθ)Z(f)))⁴]=3(E[(Re(e^(iθ)Z(f)))²])² for every θ.

Let a real Gaussian measure-preserving flow have first Gaussian chaos maximal spectral type σ, taking a finite symmetric representative. Its k-th homogeneous Wiener chaos is unitarily represented on a subspace of the k-fold tensor power of the first chaos by the Wick product. Fourier transformation of product matrix coefficients shows its spectral measures are dominated by σ^{*k}. These orthogonal chaos components span the centered L² space. This description also applies to observables pulled back from any factor of the flow.

If σ^{*k} is singular to |f|²μ and its reflection for every k≥2, the spectral projections of both real coordinates onto every higher chaos must vanish. Their means are zero, hence they are jointly in the first Gaussian chaos and are jointly Gaussian. The displayed strict deficit contradicts this. In particular this excludes every Gaussian flow, and every factor of such a flow, whose first spectral type is dominated by μ+~μ+λ, where λ is any finite absolutely continuous measure. Indeed μ*μ and μ*~μ are absolutely continuous on a compact B₃ profile by the quartic packing result. All second convolution powers of μ+~μ+λ are consequently absolutely continuous, as are all higher powers. The component |f|²μ remains singular. The same conclusion holds for the geometric Salem profiles of [GeometricProfileHilbertSchmidt.md](GeometricProfileHilbertSchmidt.md) using their Fourier fourth integral.

There is an extension when a symmetric Borel carrier of |f|²μ and its reflection is charged by at most one centered chaos order k, where k may exceed one. Then both real projections and all of their linear combinations belong to that fixed chaos. Every real projection has exactly Gaussian fourth moment. Apply the [Nualart–Peccati fourth-moment theorem](https://doi.org/10.1214/009117904000000621) to the constant sequence of the same normalized real projection: its distribution must be standard Gaussian. All real projections of Z(f) are therefore Gaussian, so Cramér–Wold contradicts the sixth deficit. The positive covariance of each projection takes care of normalization.

This exclusion concerns the spectral powers of the ambient Gaussian action. A Gaussian action with singular higher-chaos spectral mass overlapping the required carrier at several chaos orders does not satisfy the hypotheses. No claim about arbitrarily overlapping chaos spectra follows from the argument.

