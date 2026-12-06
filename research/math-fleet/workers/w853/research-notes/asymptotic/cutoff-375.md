# All band-label permutations in orders 375 through 399

Let \(D_{ij}=|i-j|\), \(A_{ij}=f(|i-j|)\), \(f(0)=0\), for a permutation of the positive path distances. Write \(q=n^{-2}\sum_d(f(d)-d)^2\). For every \(375\le n\le399\), the original permanent ratio is at least \(\exp(q/256)\). This is strict for a nonidentity \(f\). This proof uses the permanent expansion, singular moment estimates, and mixed endpoint rearrangement in the existing W853 manuscript. Its new estimates and finite domains are recorded here.

## Calibration on the actual paths

The proposed symmetric scaling at every site comes from the routine in `natural-profile/natural-finite-scales.js`. Its exact row residual and overlap certificate put the true scale within a factor 1.000001 at every site. The calibration script evaluates each of the 25 dimensions with BigInt arithmetic after creating the proposal. Write \(a_i=nu_i(0)\) and \(B_0=J-S_0\), where \(J\) has entries \(1/n\). It checks \(1.0836\le a_i\le2.542\), endpoint at most 1.086, scaled increment at most 3.923, total variation at most 2.917, and mean fourth power at most 16.42. It encloses \(\mathrm{tr}(B_0^2)\) in [.31087,.31091] and \(\mathrm{tr}(B_0^4)\) in [.06519,.06523], hence \(\|B_0\|\le .506\). It checks the previously used odd Rayleigh quotient directly on each finite path. The independent Gram and spatial checks give the inputs for the incident-subtracted deletion recurrence. All its numerical constants are checked by the combined entry point.

## Two estimates for the perturbed signed expansion

Extend the distance changes by even reflection to a circulant on the \(2n\)-cycle. If \(\mathcal T\) is the absolute Fourier multiplier of that circulant, every row of its square entry norm has sum \(2n^2q\). Let \(U=\mathrm{diag}(b_i/n)\), \(b_i=a_i v_i\), with \(v_i\le v_+\). Restrict \(\mathcal T\) to the path sites. By symmetry and \(b_i^2b_j^2\le(b_i^4+b_j^4)/2\),
\[
 \|U\mathcal T U\|_F^2\le 2q\,\overline{b^4}/n
 \le 2(16.42)v_+^4q/n.
\]
The signed circulant also has the same squared row norm. The individual row error retains the supremum bound from the earlier scripts. The preceding improvement is used only in the Frobenius estimate.

On the medium interval put \(R_0=\max(1,1.724v_+^2-1)\). For the regular and perturbative pieces \(x,y\) of an actual normalized matrix entry, \(|x|\le R_0\), \(|y|\le d_E\) with \(d_E=M^2\sqrt q\). The 256-bin geometry for \(q\le.150\) gives \(|x+y|\le D_*=\max(R_0,3.45406v_+^2-1)\). Thus the triangle inequality gives \(|x+sy|\le R_0+s\min(d_E,D_*-R_0)\) for \(0\le s\le1\), by interpolating the endpoints and alternatively using \(|y|\le d_E\). Integrate the second derivative of \(|x+sy|^p\), \(p\ge3\). The terms of order zero and one have the previous bounds. Beyond first order use
\[
 |y|^2\sum_{j=2}^p {p\choose j}R_0^{p-j}
             \min(d_E,D_*-R_0)^{j-2}.
\]
The explicit row-second-moment estimate still multiplies the whole remainder. The replacement only caps the higher powers in this remainder.

The nonnegative degree-\(2j\) paired contribution uses \(399^{2j}/(399)_{2j}\) throughout. Adverse terms and the natural upper bound use the value at 375. These orientations are justified separately in `uniform-paired-dimension.md`.

## Joining the intervals

For a nonidentity \(f\), the integer displacement has squared sum at least 2. Thus \(q\ge2/399^2>.000010\). The grouped Cauchy comparison covers [.000010,.012]; it uses radius \(.39/\sqrt q\) below .010 and \(.36/\sqrt q\) above that point. The signed degree-26 calculation covers [.012,.147] in 135 consecutive rational cells; its natural normalized permanent upper bound is 1.196004312. The mixed capacity coefficients exceed 1.22 on [.010,.015] and [.130,.150]. The capacity ladder covers every \(q\ge.147\), using successively .470, .245, .192, .181, .151 and .147. Every link compares to 1.19601 with the explicit \(q/256\) reserve. The identity gives equality directly.

Run `node cutoff-375.js natural-profile/profile.json` from `research-notes/asymptotic`. The JSON receipt records every interval, joins, exponent and checked input. There is no assertion here for orders 21–374.
