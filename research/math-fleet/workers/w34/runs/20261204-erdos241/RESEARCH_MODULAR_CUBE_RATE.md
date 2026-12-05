# A finite modular energy estimate with a cube-root error

Worker w34, Erdos 241. Written proof. W34ModularCubeRate contains candidate Lean proofs of the scalar inequalities. The analytic and finite counting argument below is written mathematics. Let A be a nonempty B3 subset of [1,N], m=|A|, q>=1, and E_q the number of ordered tuples a+b=c+d modulo q. Let c_* be the minimum scalar autoconvolution energy of a probability measure on [0,1], defined in RESEARCH_MODULAR_ENERGY.md.

For H a positive integer multiple of q, put L=N-1+H and rho=(m-1)sqrt(q/(3mH)). Then

    c_* E_q <= (2mL/q) [sqrt(1+rho^2)+rho]^2.                         (1)

In particular, uniformly when delta=qm/N<=1,

    q E_q/(Nm) <= 2/c_* + 27 delta^(1/3).                              (2)

For comparison, the December 1 preprint aiXiv:2612.00905 reports the variational coefficient with a fourth-root error, and the December 3 preprint aiXiv:2612.01375 (DOI 10.5281/zenodo.24765695) reports the explicit coefficient 2+16G/pi^2 and a fourth-root error. The earlier worker note also establishes a fourth-root error. The advance here is the finite inequality (1), the cube-root error in (2), and the simultaneous frequency bounds below. The constant-one problem still requires a restriction valid for all near-extremal sets, at densities below the scalar threshold as well.

## Proof on the product of a cyclic group and the real line

Use counting measure on G=Z/qZ and ordinary Lebesgue measure on the line. On G times the line set eta=sum_a delta_(a mod q,a). Smooth each residue component in the real coordinate with U=H^(-1) 1_[0,H], and write psi=U*U*tilde U*tilde U. Its q-periodization is exactly 1/q since H is divisible by q and the other factors have mass one. The equality holds everywhere for the continuous function psi. The triangle density U*U gives psi(0)=2/(3H).

Let E be the squared L2 norm of (eta*U)*(eta*U) on the product group. Expanding it by three labels and then the fourth label gives

    E = sum_{a in A} sum_{k in Z} g_A(a+kq) psi(kq),

where g_A(t) counts ordered u+v-w=t. The exact B3 signed-fiber bound gives g_A(t)<=2+(2m-2)1_A(t), also for m=1. Therefore

    E <= 2m/q + 2(m-1)D,       D=sum_{a,b in A: a=b mod q} psi(a-b).   (3)

For h mod q write F_h(xi)=sum_a e(ha/q+xi a), e(x)=exp(2 pi i x). Product-group Plancherel gives

    E = (1/q) sum_h integral |F_h(xi)|^4 |Uhat(xi)|^4 dxi,
    D = (1/q) sum_h integral |F_h(xi)|^2 |Uhat(xi)|^4 dxi.

Cauchy-Schwarz in the single measure q^(-1) sum_h |Uhat(xi)|^4 dxi yields D^2<=E psi(0). Solving (3) for sqrt(E) gives

    E <= (2m/q)[sqrt(1+rho^2)+rho]^2.

The nonnegative smoothed residue components all have support in [1,N+H]. By the exact tensorization (T) in RESEARCH_MODULAR_ENERGY.md their convolution energy is at least c_* E_q/L. This proves (1).

For (2) put u=delta^(1/3) and choose H=q ceil(Nu/q). When m>=2 we have H>=Nu and H/N<=u+u^3/m<=3u/2. With Y=sqrt(qE/(2m)), equation (3) gives

    Y^2 <= 1+2rho Y <= 1+(7/6)uY.

Indeed rho<=u/sqrt(3) and 2/sqrt(3)<=7/6. The quadratic has supersolution 1+3u/4 since u in [0,1], and consequently Y<=1+3u/4. With X=qE_q/(Nm), this gives c_*X<=2(1+3u/2)(1+3u/4)^2. Its right side is at most 2+(213/16)u, by expansion and u^3<=u^2<=u. Since c_*>=1/2 we have 213/16<=27c_*, proving (2). For m=1 and delta<=1 the left side of (2) is <=1.

For example, writing R=A modulo q, Cauchy-Schwarz gives E_q>=m^4/|R+R| and the same inequality with R-R. Thus m^3/N <= (2/c_*+27delta^(1/3)) min(|R+R|,|R-R|)/q. The occupancy bound via k=|R| and E_q/m^4>=2/k^2-1/k^3 in the earlier note also takes the improved rate. With the known scalar lower bound c_*>0.57463960715, these yield explicit sufficient sparsity conditions for the conjectured upper coefficient.

## A finite estimate for independently displaced frequencies

Let c_L be any rigorous lower constant supplied by the explicit dual test of Rechnitzer, arXiv:2602.07292v1, section 4 equations (40)-(44) and Theorem 1. One may take c_L=0.57463960715. The same test applies to complex densities supported on a length-L interval: its real dual function equals one on the support, so the pairing is the complex total mass z. The zero Fourier mode contributes |z|^4/2 in unit-length normalization. Holder on the remaining modes supplies the same additional multiple of |z|^4 as in (43)-(44). Scaling yields

    ||f*f||_2^2 >= (c_L/L) |integral f|^4.

This applies directly to the bounded, compactly supported densities here. For each character h one may multiply its smoothed spatial profile by a separate modulation e(beta_h x). This preserves the L2 norm of its autoconvolution while making the measured mass Uhat(beta_h)F_h(beta_h) up to harmless conjugation conventions. Moreover one may replace the raw atoms by any complex coefficients w_a with |w_a|<=1. The total smoothed fourth energy E_w is at most E, by expanding into congruent quadruples, taking absolute values and using psi>=0. Consequently

    c_L sum_{h mod q} sup_{beta real} |Uhat(beta) sum_a w_a e((h/q+beta)a)|^4
        <= 2mL [sqrt(1+rho^2)+rho]^2.                                 (4)

Taking w_a=e(theta a) allows arbitrary translations of the whole frequency grid. If s=|supp(w)|>0, the same estimate holds with s in place of m by applying the proof to that subset. The supremum is independent for each h.

In particular, as delta tends to zero, choose H as in (2). Uniformly for |beta|<=delta^(-1/6)/N we have |Uhat(beta)|^4 >= 1-O(delta^(1/3)) by the box sinc formula. Thus the sum of local fourth-power maxima of the raw weighted Fourier polynomial on a translated q-grid, each with this radius, is <=(2/c_L+O(delta^(1/3)))Nm.

When w_a=1 and the grid is untranslated, reserve the principal spatial component using positivity and the exact c_* instead of c_L. This yields

    c_L sum_{h!=0} sup_beta |Uhat(beta)F_h(beta)|^4
        <= 2mL [sqrt(1+rho^2)+rho]^2 - c_* m^4.                        (5)

In a sequence with m^3/N -> 2/c_* and qm/N ->0, (5) forces the whole sum of normalized fourth powers at the nonzero grid frequencies and their individual perturbations of size <=delta^(-1/6)/N to tend to zero.

## Mixing of pair positions and growing residues

Under the hypotheses just stated, fix a continuous test Phi on [0,1]^2. Define the complex measure on residues

    nu_Phi(r) = m^(-2) sum_{a,b: a+b=r mod q} Phi(a/N,b/N).

Then its l1 distance from the uniform measure of the same total mass tends to zero. This also holds with a-b in place of a+b. For Phi(x,y)=e(sx+ty) with s,t fixed, the nonzero discrete Fourier coefficients are products of normalized values of F at h/q+s/N and h/q+t/N (with the sign of h changed for the second factor of a difference). By Cauchy-Schwarz, their squared l2 sum is at most the geometric mean of the two normalized fourth-power sums in (5). Discrete Parseval and Cauchy-Schwarz bound the l1 distance by the square root of that sum. Approximation of Phi by finite linear combinations of such products costs at most twice its uniform approximation error in l1, independent of q. Uniformity over any compact family of continuous tests follows by a finite net. The resulting pair estimate is stronger for q=o(N/m) than the triple-sum law for q=o(N) in RESEARCH_MODULAR_TRIPLE_EQUIDISTRIBUTION.md.

Sources: Ethan Patrick White, An optimal L2 autoconvolution inequality (Canadian Mathematical Bulletin, https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/an-optimal-l2-autoconvolution-inequality/8D109D51F271CC78EBDA2C99FB35612D). Andrew Rechnitzer, arXiv:2602.07292v1, https://arxiv.org/html/2602.07292v1 . Yi Yu, https://aixiv.online/abs/2612.01375 and https://zenodo.org/records/24765695 . Yi Yu's December 1 primary manuscript is DOI 10.5281/zenodo.24732468, https://zenodo.org/records/24732468 . Its Section 1 theorem gives the fourth-root error with 2/kappa; its proof chooses the smoothing length at the fourth-root scale. The infimum kappa over bounded probability densities equals c_*: shrink a finite-energy probability into an interval of length 1-delta, then convolve with a probability box of width delta. Scaling and Young's inequality bound its energy by c_*/(1-delta) for a minimizing measure, and real autocorrelation and autoconvolution have equal L2 norm by Plancherel. No priority beyond the explicit comparisons above is asserted.
