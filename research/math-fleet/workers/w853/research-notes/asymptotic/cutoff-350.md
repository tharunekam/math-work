# All path-band permutations in orders 350 through 374

Use the notation and the paired-term orientation of cutoff-375.md. For all \(350\le n\le374\) and every permutation of the positive distance labels,
\[
 \log\frac{\operatorname{per}A}{\operatorname{per}D}\ \ge\ q/256,\qquad
 q=n^{-2}\sum_{d=1}^{n-1}(f(d)-d)^2.
\]
The natural path attains equality when \(q=0\). The argument uses two improvements to the small and medium comparisons.

## Keep both sine factors in the Fourier estimate

Write \(\delta_d=f(d)-d\) and \(p_d=\sum_{s\le d}\delta_s\ge0\). The last prefix is zero and \(\sum p_d=n^2q/2\). For \(\theta_h=\pi h/n\), the eigenvalue of the even displacement circulant is \(2\sum\delta_d\cos(d\theta_h)\). Its absolute value is at most
\[
 4|\sin(\theta_h/2)|\sum_d p_d|\sin((d+1/2)\theta_h)|.
\]
Put \(z_i=B_0^{1/2}e_i\), \(0\le i<n\). For any real amplitudes \(w_i\), use the zero-extended features \(w_i z_i\) and the unnormalized Fourier energy \(P_h(w)=\|\sum_i w_i z_i e^{-i\theta_h i}\|^2\). Define
\[
 J(w)=\max_d\ n^{-1}\sum_{h=0}^{2n-1}P_h(w)
       |\sin(\theta_h/2)\sin((d+1/2)\theta_h)|.
\]
In the small-range trace \(\mathrm{tr}(B_0 P U T U P)\), with \(U_{ii}=b_i/n\), each Fourier frequency contributes \(P_h(b)|\lambda_h|/(2n^3)\); the preceding inequality therefore bounds this trace by \(qJ(b)\). In the medium calculation apply the same estimate to the \(w_i z_i\) part of the centered features \(w_i z_i-b_i\bar z_v\), with \(w_i=a_i v_i^2\). The variance correction for the second part is unchanged. For each \(d\), the square-root weighted energy is a Hilbert seminorm, hence \(\sqrt{J(w)}\le\sqrt{J(a)}+\sqrt{J(w-a)}\).

Compute \(J(a)\) at each dimension directly. Its real Fourier powers are \(P_h(a)=c_0+2\sum_{d=1}^{n-1} c_d\cos(d\theta_h)\), where
\[
 c_d=n^{-1}\sum_{i+d<n}a_i a_{i+d}
        -d n^{-2}\sum_{i+d<n}a_i^2a_{i+d}^2.
\]
The integer checker encloses both sums termwise using the certified scale factor 1.000001. It uses Machin's identity with alternating rational arctangent remainders to enclose \(\pi\); a Taylor enclosure on each first quadrant gives signed sine and cosine intervals. The largest resulting upper endpoint over all 25 orders and all relevant \(d\) is .142005737 at \(n=350,d=64\). All sine factors in the energy are nonnegative after taking absolute values.

For \(e_i=w_i-a_i\), Parseval and Cauchy–Schwarz yield
\[
 J(e)\le\frac1n\sqrt{\left(\sum_i e_i^2\right)
 \left[e_0^2+e_{n-1}^2+\sum_i|\Delta e_i|^2+
       \frac2n\sum_{i=0}^{n-2}|e_i e_{i+1}|a_i a_{i+1}\right]}.
\]
Indeed use the upper weight \(|\sin(\theta_h/2)|\). The two Parseval sums are obtained using \(B_{0,ii}=1/n\) and \(B_{0,i,i+1}=1/n-a_i a_{i+1}/n^2\), including the two zero-extension boundary crossings. With \(w=a v^k\), \(k=1\) or \(2\), write \(t=\max|v-1|\) or its upper bound, \(\sum|v-1|\le A_vq\), and \(m=\max a_i\) or its upper bound. Then \(\sum e_i^2\le m^2 c_k^2 t A_v q\) where \(c_1=1,c_2=2+t\). Each endpoint is at most \(a_{\rm edge}c_kt\). For \(\sum|\Delta e|^2\) use \((D_w+D_a)(W_w+W_a)/n\), where \(D\) denotes \(n\) times the maximum adjacent increment, and \(W\) total variation. The last interior sum is at most \(2m^2\sum e_i^2/n\) including its prefactor. The programs take the smaller of this Fourier envelope and the previous frequency bound.

## A weighted adjacent derivative including the lost endpoint

Put
\[
 D_3=\max_d\left(\sum_{i+d+1<n} a_i|\Delta a_{i+d}|+
                         a_{n-1-d}a_{n-1}\right).
\]
The calibration certifies \(D_3\le6.47\) directly from the finite-site natural scales. More explicitly, if the integer proposals divided by their unit are \(x_i\), \(c=1.000001\), each \(a_i\in[x_i/c,cx_i]\). Bound the displayed expression by \(c^2D_3(x)+2n c(c-1)\max x_i^2\), using the triangle inequality on each increment.

The natural-distance term in the adjacent difference of \(1/b_j\) is a signed sum of neighboring scales. Reflection about the center cancels paired summands and leaves a single positive unmatched interval, so, after multiplication by \(b_j b_{j+1}\), its absolute value is at most \(v_+^3|\Delta a_j|\). For the displacement part let \(\rho=\sqrt{q/n}\), \(M=\max b_i\), \(e'=\max(b_0,b_{n-1})\), with upper bounds understood. Summing the shifted convolution differences over \(j\) gives total absolute value at most \(2M^2\rho(W+e')\), where \(W\ge\mathrm{TV}(b)\). Explicitly, shift the even displacement kernel onto the zero-extended scales. Its absolute sum over the full signed distance range is \(2\sum_d|\delta_d|\le2n^2\rho\). For interior scale differences this costs at most \(2n^2\rho W\). The two boundary jumps contribute jointly at most \(2e'\sum_d|\delta_d|\le2n^2\rho e'\), since each boundary sees one side of the symmetric kernel. Multiply by \(M^2/n^2\).

Thus the absolute weight differences of adjacent bands including their lost endpoint cost at most
\[
 v_+^4D_3+2M^3\rho(W+e')
\]
in the bracket multiplying \(K_1/n\) in the natural first-variation formula. Here the scale-ratio upper bound used by the checker satisfies \(v_+\ge1\), so the two endpoint factors are covered as well. Other first-variation terms are unchanged.

## Coverage and reproduction

The finite Gram and delete-two recursions check \(K_1\le14.033,\ K_2\le36.873,\ h_2\le12.460\) at \(350\le n\le374\). The weighted gradient, natural traces and profile constants are evaluated at every order. The degree-26 Cauchy check covers [.000010,.013] in 261 cells; a nonidentity has \(q\ge2/374^2>.000010\). Its least normalized slack is .0396367. The signed real comparison covers [.013,.147] in 141 cells, using degree 26 below .130, degree 24 at and above .130, and half-thousandth cells beginning at .140. Its worst adjusted lower is 1.1971099, whereas the natural upper is 1.196391790. All positive paired factors use the largest dimension 374. The smaller geometry interval \(q\le.147\) gives raw overlap .290650831 and normalized entry at most 3.433868743; the medium computation uses outward relaxations. The mixed endpoint capacity argument covers [.147,.148], [.148,.152], [.152,.185], [.185,.195], [.195,.245], [.245,.470], and the universal lower scale covers [.470,infinity). Direct mixed gains also cover the capacity floors used inside both small and medium intervals.

Run `node cutoff-350.js natural-profile/profile.json` in `research-notes/asymptotic`. The combined JSON contains all inputs and worst cells. This conclusion combines with the corrected 375-and-up path. Orders 21 through 349 remain open in the unrestricted comparison at the time of this calculation.
