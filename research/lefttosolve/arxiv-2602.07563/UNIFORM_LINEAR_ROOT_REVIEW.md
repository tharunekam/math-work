# Root review: an absolute linear long-side threshold

2026-12-04. Source UNIFORM_LINEAR_FULL_DISK.md, blob 8b2090ae1da92c3d8223c348e6b919b0a06314b8. Root read every step, including the all-truncated gas, the sharp root bound, the endpoint integration and the reconstruction of its analytic saddle. Both other proof agents independently passed the same immutable source. The conclusion is ordinary mathematics: one absolute C suffices for every m>=n>=k>=2 with m>=Ck throughout the original disk. The remaining bounded-aspect boards are not covered by this general conclusion, and no Lean or official checker verdict is asserted.

## Exact physical margin

I independently expanded
2(1-beta) Re(delta-beta)-|delta-beta|^2
=2 Re(delta)-|delta|^2-2 beta+beta^2.
The physical disk therefore gives the lower bound -2 beta. Multiplication by the real/imaginary saddle coordinates proves 2rP-Y>=cI/b in the stated region, because beta/|h|=exp(-L) and Y<=L+C I. This has no bL restriction. The integer surplus also gives 1/k<=beta/(1-beta), so the isolated endpoint coefficient p=tau beta+sigma/k is O(tau beta). Both facts are indispensable; neither is a generic bound for an arbitrary queue.

## All-truncated first-meeting law

The two parts of the bare site law are correct: U=M contributes h exp(-rM), and V=M<U contributes u exp(-rM) h exp[-h(U-M)]. Their total mass is exactly 1-exp(-y). On the vertical path M has the real rate r=1-beta; the residual U integral has bounded mass and length moment C/b. The factor exp(C tau Re(U-M)/k) is absorbed by the residual rate, since 1/k<=C beta and beta/b=exp(-L).

The geometry gives rP>=Y/2+cI/b and length(T)<=C P/b. Consequently any fixed polynomial length factor times exp(-cP+c2/b) is uniformly bounded. The positive-pair tree majorant A(M)=C1 tau[1+min(length(M),1/b)] thus has bounded neighbor integrals, M first moment C and U first moment C/b. The order of choosing C1 and then tau is valid: moment bounds with the extra exponential may first be fixed for C1 tau below a prescribed small constant. This proves the ordinary insertion ratios for every subset and the stated field family.

## The root marginal and endpoint derivative

For a fixed root j, Re B_ij<=sigma(Re U_i+Re M_i)/k charges every root pair's exponential cost to its neighbor. This removes the dangerous full tau Re M_j term. The resulting neighbor factor is covered by the same residual moment estimate. Expanding the root-connected component and deleting its complement gives the pointwise bound (6), with e^{A(M_j)} and only the genuinely small one-body coefficients at that root. No uniform moment of a separate late-U tail site is invoked.

Differentiating the symmetric cutoff cube gives G'(y)=k exp(-y) Z_pt exactly. The ordinary insertion gives G/Z0=(1-exp(-y))(1+O(tau)). With U_root=T, the incoming min fields are exactly M_j. Integrating the remaining root V using its survival, then differentiating its reward, gives (8) with the isolated p term and the sum of the actual complex probabilities U_j>t. The one-body field interpolation used to bound W stays inside the proved field class; its log derivative uses the pointwise root bound, so W(0)=1+O(tau) and |W(t)|<=exp[C tau(1+min(length(t),1/b))].

On the vertical segment, first-piece M contributes exp(-H). For M on the vertical segment before t, integration of the residual survival gives 1/b, not the whole preceding path length. For M after t, only the remaining interval length (Y-H)/b appears. Thus the second term in (10) has 1+Y-H and does not acquire an erroneous factor Y at its endpoint.

After multiplying by the inserted V survival, the early-M term costs exp(-rP) times a polynomial path length. The late-M term costs b^(-2) exp(-2rP+Y+C tau/b+small fields). The exact physical two-lifetime margin absorbs this uniformly, including when bL is arbitrarily large. The isolated term has p/b=O(tau exp(-L)); if Y<=L that factor directly pays exp(Y), and if Y>L the relation Y-L<=C I and the same margin pay it. Equation (3) controls the remaining one-body endpoint fields on the entire outgoing tail. Hence Z_pt/Z0=1+O(tau) uniformly.

## Analytic reconstruction and completion of the sufficient bound

The region is invariant under adding positive multiples of 1+i and has fixed-radius neighborhoods along the actual saddle paths. Integrating the holomorphic logarithmic derivative from y to infinity therefore costs only C k tau exp(-Re y). The limiting full-cutoff integral exists on the resulting good physical ray, is independent of finite path corners, and is nonzero by the straight-ray ordinary gas estimate. This fixes the actual logarithm branch and gives G/G_infinity=exp[-k exp(-y)D] with D=1+O(tau+exp(-Re y)), including the required derivative bounds. No arbitrary logarithm branch or unproved nonzero limiting constant is used.

At bounded initial heights the earlier broken-path insertion proof still applies, since the height bound is fixed before the cap is reduced. At all later heights the reconstructed D gives the same suppression and inclined Gaussian as the already reviewed logarithmic proof. The physical infinite-ray deformation uses strict endpoint decay for each fixed parameter and remains valid independently of L. The integer surplus makes the Gaussian parameter large as the cap shrinks.

The full disk follows by the stated disjoint cases: bounded-away-from-zero surplus uses the previous nonsaturated linear theorem; exact saturation uses the established m>=18k half-plane theorem; small positive surplus near the pole uses this proof and the preceding compact-ratio/nontangential pieces; the complement of a fixed cap uses the finite-row Ck/|delta| bound. All constants can then be fixed absolutely. Finite ranks may be included with the previously Lean-checked 18000 k^(3/2) theorem after a finite increase of C.

Verdict: PASS as an ordinary theorem with an existential absolute constant. The unrestricted arxiv-2602.07563 task remains IN_PROGRESS.

