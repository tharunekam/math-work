# Two signed moment bounds for the centered Fourier comparison

Let P=I−J project off constants, with Jᵢⱼ=1/n. Let B₀=J−S₀≥0 be the centered naturally scaled path matrix, which has diagonal 1/n. Let E be the signed raw perturbation, V=diag(vᵢ) its positive further scaling, X=PVB₀VP, F=PVEVP, and Y=PVJVP. The actual centered endpoint is X−F−Y. Use v≥max vᵢ, s≥∑(vᵢ−1)², u≥‖E‖op, and λₑ bounding B₀ on centered reflection-even vectors. Put
\[
 d=(1+v+v\sqrt{\lambda_e})\sqrt{s/n}.
\]
Write A=VPV. Since B₀ annihilates constants,
\[
 (A-I)B_0^{1/2}=(V^2-I)B_0^{1/2}-VJ(V-I)B_0^{1/2}.
\]
The first term has Frobenius norm at most (1+v)√(s/n), using the diagonal 1/n. For the rank-one term, (V−I)1 is reflection-even and its constant component is killed by B₀. The norm of this term is at most v√(λₑs/n). Thus ‖(A−I)B₀½‖F≤d.

Suppose e²≥tr(B₀E²). Then
\[
 \operatorname{tr}(XF^2)=\|PV E A B_0^{1/2}\|_F^2
 \le v^2(e+u d)^2.
\]
The existing one-marked natural Frobenius Gram can supply e. If g≥‖B₀½EB₀½‖op, one also has
\[
 \|X^{1/2} F X^{1/2}\|_{op}
  =\|B_0^{1/2} A E A B_0^{1/2}\|_{op}
  \le g+u(2\sqrt{\|B_0\|_{op}}d+d^2).
\]
The equality follows from the polar factorization of PVB₀½. The inequality is its two-sided perturbation expansion about A=I.

For a certified g, let aᵢ=nuᵢ be the natural path scales, T_d the symmetric band with entries aᵢaⱼ at |i−j|=d, and D_d=T_d−T_{d+1}. For a permutation of the positive distances, put δ_d=f(d)−d, P_d=∑_{j≤d}δ_j and q=n⁻²∑δ_d². Then P_d≥0, P_{n−1}=0 and ∑P_d=n²q/2. Summation by parts gives E=n⁻²∑P_dD_d. Hence
\[
 g=(q/2)\sqrt{\max_d c_d},\qquad c_d=\operatorname{tr}(B_0 D_d B_0 D_d).
\]
Indeed c_d is the squared Frobenius norm of B₀½D_dB₀½. No commutativity between B₀ and D_d is assumed. The attached checker pins the natural proposal by its row residual and pairwise normalized overlap, uses the multiplicative 1.000001 enclosure, calculates outward 10⁻¹² intervals for each entry of B₀D_d by signed sparse multiplication, and sums the upper endpoints for (B₀D_d)ᵢⱼ(B₀D_d)ⱼᵢ. The largest certified c_d is .179237662224 at n=51 and .097867245315 at n=69. The JSON gives all 19 orders.

For any λ>‖F‖op in the positive spectrum of X±F, expand the compressed resolvent of ±F to order two. Its top eigenvalue equals one at the top such λ, and any such λ has an eigenvalue one of the compression. If x≥‖X‖, b≥‖X½FX½‖ and w≥tr(XF²), then
\[
 \lambda\le x + b/\lambda + w/[\lambda(\lambda-\|F\|_{op})].
\]
Both signed moment upper bounds can be combined with existing valid bounds by taking the smaller. A direct two-block bound follows from |〈X½v, |F|X½v〉|≤√(xw) for unit v. The squared cross-block norm in the Gram factorization of X+|F| is therefore at most √(xw), and
\[
 \lambda_{\max}(X\pm F)\le
 \tfrac12\{x+\|F\|+\sqrt{(x-\|F\|)^2+4\sqrt{xw}}\}.
\]
For X−F−Y negative spectral magnitude is at most ‖F‖+‖Y‖, and positive spectral magnitude is bounded by that for X−F. All these are estimates for the actual signed endpoint. The Fourier positive majorant Z continues to use its own norm in any mixed trace involving Z.

The calculations above supply coefficients for possible scalar-cell refinements. An energy shell requires a separate successful replay if these bounds are substituted.
