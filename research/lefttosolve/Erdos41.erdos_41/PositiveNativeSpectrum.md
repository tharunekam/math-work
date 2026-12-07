# Uniform cubic integrability of positive native-spectrum measures

Let \(A\subset\mathbb Z\) be an arbitrary ordinary \(B_3\) set, and \(D=A-A\), including zero. Every positive probability measure \(\nu\) on the circle with \({\rm supp}\,\widehat\nu\subset D\) has a density \(v\) satisfying
\[
 \int v^2 \le \Gamma,\qquad \int v^3\le\Gamma^2,\qquad
 \Gamma=4+2\sqrt2. \tag{1}
\]
No density hypothesis on \(A\) is required. The exponent three is optimal, including for one fixed infinite set and one fixed probability. The proof uses ordinary integral additive relations through order three.

## Two exact trace identities

First take a nonnegative trigonometric polynomial \(v\) of mean one with spectrum in \(D\). Take a finite set \(F\subset A\) containing the endpoints of all the nonzero native frequencies in its Fourier expansion. Every nonzero native gap has a unique ordered endpoint pair by \(B_2\). The Hermitian matrix \(B\) on \(F\) has zero diagonal and \(B_{ij}=\widehat v(i-j)\) off the diagonal. Write \(t={\rm tr}(B^2)\). Then
\[
 \int v^2=1+t,\qquad \int v^3=1+3t+2{\rm tr}(B^3). \tag{2}
\]
Indeed a zero-sum triple of nonzero directed gaps has equal multisets of three heads and three tails, by \(B_3\). Thus its three directed edges form a balanced directed multigraph. It has no loops. The only possibility is a directed cycle through three distinct vertices: a two-cycle would leave one loop, and a repeated vertex in a three-step closed walk would require a loop. Its three distinct directed edges have six input orders. Exactly three are cyclic orders counted in \({\rm tr}B^3\). This proves the factor two for complex Hermitian coefficients as well. The two directed path alternatives are also expressed by the Lean source [ExactNativeGapConvolution.path_cases](https://github.com/tharunekam/math-work/blob/214b90dd9b23a498b766479f397d260b9db4daef/research/lefttosolve/Erdos41.erdos_41/ExactNativeGapConvolution.lean), with ordered native-gap enumeration in that module. The terms with a zero gap supply \(1+3t\).

Positivity gives \((1+t)^2\le\int v^3\) by Cauchy–Schwarz applied to \(v^{1/2},v^{3/2}\). For all real eigenvalues of a Hermitian matrix, \({\rm tr}(B^3)\le({\rm tr}(B^2))^{3/2}\). Therefore
\[
 t^2\le t+2t^{3/2},\qquad \sqrt t\le1+\sqrt2.
\]
The bound on \(\int v^3\) follows by substituting this last inequality in (2): \(1+3t+2t^{3/2}\le\Gamma^2\). For a general positive \(\nu\), convolve with the mean-one Fejér kernels. The resulting nonnegative polynomials retain the native Fourier support. Weak compactness of the bounded \(L^3\) ball and convergence to \(\nu\) as measures give an \(L^3\) density and both bounds. In particular \(\sum_{d\ne0}|\widehat\nu(d)|^2\le(1+\sqrt2)^2\).

## Universal native and complementary finite bounds

For \(H\ge1\), use the symmetric integer frequency sets \(S=D\cap[-H,H]\), \(S'=\{0\}\cup([-H,H]\setminus S)\), and the peak-to-mean Turán functional of [NativeHigherTuran.md](NativeHigherTuran.md). Uniformly in all \(A,H\),
\[
 \mathcal T(S)\lesssim H^{1/3},\qquad \mathcal T(S')\gtrsim H^{2/3}. \tag{3}
\]
In addition \(\mathcal T(S)\le1+(1+\sqrt2)\sqrt{|S|-1}\) by Cauchy–Schwarz on the Fourier coefficients.

To verify (3), use \(Q=4H+1\) and identify \(S\) with its residues. For a nonnegative function on \(\mathbb Z/Q\) whose Fourier coefficients are supported on \(S\), its second and third sampled moments still satisfy (2): the contributing sums of at most three frequencies have absolute value at most \(3H<Q\) as integers. Thus every such function normalized to mean one satisfies \(v(0)^3/Q\le\Gamma^2\). This gives the native upper bound in the cyclic group and hence for continuous trigonometric polynomials sampled there. For the complementary lower bound, finite linear-programming duality gives the product \(Q\) for the peak-to-mean functionals of the cyclic standard complements. Take a mean-one, nonnegative cyclic complementary extremizer \(p\); hence \(p(0)\ge Q^{2/3}\Gamma^{-2/3}\). The polynomial
\[
 Q^{-1}\sum_{r=0}^{Q-1}p(r)\,{\rm Fej\acute er}_H(\theta-r/Q)
\]
is nonnegative, has mean one, and its Fourier coefficients at the native nonzero frequencies of absolute value at most \(H\) vanish. Its value at zero is at least \((H+1)p(0)/Q\). This proves the integer complementary estimate. The duality used here is [Matolcsi–Ruzsa, Theorem 4.2](https://arxiv.org/pdf/1207.1781#page=6).

## One measure over many moving scales

For every positive native-spectrum probability and every \(j\ge0\), set
\[
 E_j=2^{2j/3}\sup_{|I|\le2^{-j}}\nu(I)
\]
where intervals may move independently. Then \(\sum_j E_j^3\lesssim1\) uniformly in both \(A,\nu\). To see this, let \(v^*\) be the decreasing rearrangement on \([0,1]\) and \(b_k=(\int_{2^{-k-1}}^{2^{-k}}(v^*)^3)^{1/3}\). The greatest mass on any interval of length \(2^{-j}\) is bounded by \(\int_0^{2^{-j}}v^*\). Hölder on the dyadic subintervals gives \(E_j\le\sum_{k\ge j}2^{-2(k-j)/3} b_k\), whose \(\ell^3\) norm is bounded by (1). In particular a fixed relative concentration can occur at only \(O(\varepsilon^{-3})\) dyadic scales in a given measure. The same bound applies to \(2^{-j/3}\sup_\theta (\nu*{\rm Fej\acute er}_{2^j})(\theta)\): on the \(k\)-th distance shell about \(\theta\) the kernel is bounded by \(C 2^j 2^{-2k}\), giving another summable geometric convolution.

When the whole \(A\) is cubically capped, the last Fejér bound improves to uniform \(\ell^2\), even after arbitrary rotations of the individual Fourier coefficients. Here is the needed count for the *global* difference spectrum, with arbitrary endpoints. The number of distinct ordered native gaps \(d\in(0,T]\) is finite by integrality; each has unique endpoints. Take an anchor interval \([0,T]\) with \(n\gtrsim_D T^{1/3}\) sites for large \(T\), which follows directly from the cap. For each such \(d=b-c\) and each anchor \(a\ne c\), \(a+b-c\) is a proper signed label, in \([0,2T]\) (the subtracted site differs from both positive sites). Such a signed label has at most two ordered positive presentations by ordinary \(B_3\) multiset cancellation. Consequently \((n-1)|D\cap(0,T]|\le2(2T+1)\), giving \(|D\cap(0,T]|\lesssim_D T^{2/3}\). In dyadic frequency band \(k\), write \(b'_k\) for the \(\ell^2\) norm of the nonzero Fourier coefficients. The normalized sum of absolute values up to \(2^j\) is at most \(C_D\sum_{k\le j}2^{-(j-k)/3}b'_k\) after treating the finite first band. Its squared sum is bounded by (1) and geometric convolution.

These estimates concern one measure over many scales, uniformly over all measures. A different extremizer may operate at each scale. Indeed if a cubically capped row existed, its first \(n\) sites would yield the positive polynomials \(|\sum_{i\le n} e(a_i\theta)|^2/n\), of degree \(O(n^3)\) and height \(n\) at zero. Every fixed nonzero Fourier coefficient of this sequence has magnitude at most \(1/n\) by native uniqueness, so the extremizers converge weakly to Haar measure. Compactness alone yields no one measure realizing all the scale-dependent lower bounds.

## Uniform sharpness and one fixed infinite example

An \(n\)-site ordinary \(B_3\) block of diameter \(C n^3\) makes \(v_n=|\sum_{a\in F}e(a\theta)|^2/n\) at least \(c n\) on an interval of length \(c'/n^3\) about zero. There are such blocks for arbitrarily large \(n\), for example \(p\)-point integer moment curves: for a prime \(p>3\) take sites \(t+(4p)[t^2]_p+(4p)^2[t^3]_p\), \(0\le t<p\). Three-sums are carry-free, and Newton's identities in \(\mathbb F_p\) identify the unordered triples. Thus \(\int v_n^p\) grows without bound for every fixed real exponent \(p>3\) (here the moment exponent is independent of the prime).

One single infinite row also attains this endpoint failure. Given any finite previous \(B_3\) row \(E\), take one such finite donor \(F\) and add \(L+\ell F\), where \(\ell>3\,{\rm diam}(E)+1\) is a positive integer and \(L\) is large enough to separate the sums using different numbers of new sites. For equal numbers of new sites the old sum difference has absolute value below \(\ell\); reducing modulo \(\ell\) fixes the old sum, and then both old/new multisets are uniquely recovered. The pure old and pure new comparisons require only their original \(B_3\) properties. This constructs one infinite \(B_3\) with donors of any desired successive sizes. Integer dilation and translation preserve the Haar \(L^p\) norms of each donor polynomial. Choose positive weights \(\beta_j=2^{-j}\) and donor sizes \(n_j\ge e^{j^2}\). The normalized nonnegative sum \(v=\sum_j\beta_j v_j\) is a probability density of native spectrum. For every fixed \(p>3\), \(\int v^p\ge\beta_j^p\int v_j^p\gtrsim_p2^{-jp}n_j^{p-3}\) is unbounded as \(j\to\infty\), while (1) still applies. This construction has no assertion of bounded cubic price at every rank.

The exact checker enumerates all ordered native zero triples and both trace moments for complex Hermitian coefficients, including the discrete-grid alias check. The analytic bounds and the infinite example in this note are paper proofs.
