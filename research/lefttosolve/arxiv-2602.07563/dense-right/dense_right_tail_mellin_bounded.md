# Bounded-height zero-freeness of the exact balanced Mellin conditional factor

In the balanced physical Mellin representation for the \(2k\)-by-\(2k\) board, let \(\sigma=t/k\), \(q=(1/2)/(1+\sigma/2)\), \(d=1-q\), \(\alpha=(1+\sigma)/2\), and \(Y=\Re y,\ R=|y|\). For \(k\ge1024\), \(|\sigma|\le1/8\), the full conditional scalar-integrand factor \(G_k(y,\sigma)\) has no zeros in
\[
 Y\ge4,\qquad |\Im y|\le 2+\tfrac98(Y-4).
\]
It includes the marked ordinary and distinguished one-label factors and the continuous pair-price interaction. This is a statement about the integrand of the physical Mellin transform. It leaves the uniform complex scalar saddle and tail comparison open.

Use BALANCED_FIXED_ASPECT_FIRST_POLE_CAP.md, Git blob d6e7cfb9033479b3d021e1e8cffc57985026e2e7, for the exact labelled integral, the repulsive connected-graph tree bound and the site-deletion argument. Write the variables of a label as \(0\le m\le s\le1\), with \(m=\min(s,r)\) after clipping its V coordinate. The unnormalized total variation of an ordinary label, after division by the modulus of its exact mark mass and including its U normalization, is precisely
\[
 \frac{R^2}{|1-(1+dy)e^{-y}|}e^{-Y(1-s+m)}ds\,dm\quad(m<s),\qquad
 \frac{|q|R}{|1-(1+dy)e^{-y}|}e^{-Y}ds\quad(m=s).
\]
At the distinguished label \(s=1\), the continuous density is \(R e^{-Ym}dm/|1-d e^{-y}|\) and the atom at \(m=1\) has mass \(|q|e^{-Y}/|1-d e^{-y}|\). The diagonal terms follow by integrating each exponential tail before taking the absolute value. Both denominators are separated from zero on the region, using \(|d|\le(1+|\sigma|)/[2(1-|\sigma|/2)]\).

Use \(\nu=\nu_0+\nu_1/k\), the sum of the ordinary variation and \(1/k\) times the distinguished variation. Every branch in a rooted tree carries the physical factor \(1/k\). Summing its endpoint labels and allowing repeats gives this measure as an upper bound. Choose \(\rho=1/5\) and pay the deletion weight \((1-\rho)^{-1}\) per edge. The positive attachment operator is
\[
 (\mathcal K f)(s,m)=\frac{|\alpha|R}{1-\rho}\int[(m'-s)_++(m-s')_+]f(s',m')\,d\nu .
\]
Here \(\Re(\alpha y)>0\) on the entire region because \(|\sigma|R<Y\). Thus all physical Boltzmann factors have modulus at most one as required for the connected-tree inequality. Starting at zero use \(A_{n+1}=\mathcal K e^{A_n}\). If a nonnegative pointwise supersolution bounds the iterations and \(\int(e^A-1)d\nu_i\le\rho\) for each root type \(i\), the weighted sum of polymers containing that site is at most \(\rho\). Deleting a site in the finite polymer partition then gives all ratios within \(\rho\) of one by induction, since the product of smaller-volume inverse ratios costs at most \((1-\rho)^{-(|P|-1)}\). Hence the pair partition, and therefore \(G_k\), is nonzero.

## Two spatial functions suffice

Write \(A(s,m)=a(s)+b(m)\). The operator has this form on every input: the first directed term depends only on \(s\), the second only on \(m\). For the separable exponential input \(e^{a(s)+b(m)}\), the continuous ordinary \(s\)-marginal is
\[
 u(s)e^{a(s)}\int_0^s v(m)e^{b(m)}dm,\qquad
 u(s)=R^2e^{-Y(1-s)}/|1-(1+dy)e^{-y}|,\quad v(m)=e^{-Ym}.
\]
The continuous ordinary \(m\)-marginal is \(v(m)e^{b(m)}\int_m^1u(s)e^{a(s)}ds\). Add the exact diagonal density times \(e^{a+b}\) to each, and the distinguished contributions separately. The two positive-part kernels reduce to a twice integrated tail and a twice integrated prefix of these one-variable marginals. For the ordinary site-deletion integral use \(e^{a+b}-1=(e^a-1)e^b+(e^b-1)\); the distinguished root at \(s=1\) uses the exact \(a(1)=0\) of every iterate.

The directed checker dense_right_tail_mellin_bounded.cpp encloses all these integrals with upper cell masses on a uniform dyadic mesh of \([0,1]\). In marginalizing it charges the entire diagonal grid square instead of its physical triangle. For the double prefix or tail integral charge a bin at its farthest endpoint, equivalently use two successive prefix or tail sums. Ordinary and distinguished site variations are computed individually. The numerical supersolution is arbitrary: only the final componentwise upper-map comparison and the two strict root-deletion inequalities enter the proof. Bounds use \(k\ge1024\), the full closed \(\sigma\)-disk and each closed \(Y\)-cell. Numerical operations use the binary64 finite/nearest assumptions and guards \(4\cdot10^{-14}(1+|x|)\) as in the physical balanced checker. Exponential upper bounds use a positive degree-16 Taylor series after reducing to modulus at most \(1/8\); for positive arguments the tail is below \(10^{-25}\), for negative arguments use the reciprocal of a downward bound on the positive Taylor sum. Squarings are upward. The strictly positive tested margin exceeds \(10^{-5}\). Compile with the same floating-point flags and run
~~~
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_tail_mellin_bounded.cpp -o dense_right_tail_mellin_bounded
./dense_right_tail_mellin_bounded 256 1024 4 32 2 .125 448 1.125
~~~
The maximum ordinary and distinguished site enclosures were respectively 0.149483 and 0.097699 rounded upwards. All 448 closed height boxes passed. The minimum difference between a candidate supersolution component and its upper-map image exceeded 0.00001999.

## The infinite wedge

For \(Y\ge32\), rescale both label coordinates by \(Y\), now denoting them by \(0\le m\le s\le Y\). Set \(c=R/Y<1.51\). In these variables the kernel prefactor is \(|\alpha|c/(1-\rho)<1.07\). Both ordinary coordinate marginals are bounded respectively by \(2.30e^{s-Y}ds\) and \(2.30e^{-m}dm\). Indeed before division by the common denominator their exact densities are \(c^2 e^{s-Y}+(|q|c-c^2)e^{-Y}\) and \(c^2e^{-m}+(|q|c-c^2)e^{-Y}\), and \(|q|<c\). The denominator exceeds 0.999. For the distinguished root the \(s\)-mass at \(Y\) is at most 1.53; its \(m\)-marginal is bounded by \(1.52 e^{-m}dm+0.54e^{-Y}\delta_Y(dm)\).

Write \(w=e^{-s}+e^{m-Y}\le1+e^{-Y}\). The preceding marginal bounds give \(\mathcal K1\le2.5w\), by integrating the two positive parts; the distinguished term is weighted by \(1/k\) and its \(m=Y\) atom uses \((Y-s)e^{-Y}\le e^{-s}\). Also \(\int w^2d\nu\le10e^{-Y}\), since each squared exponential under the corresponding ordinary marginal contributes at most \(2.30e^{-Y}\). The same integration with distinguished marginals and the \(1/k\) weight stays below the displayed total. Only one directed edge length is positive. Both are at most \((Y-s')+m'\), whose squared \(\nu\)-integral is bounded by 19 using the two marginals and the exponential second moment 2. Cauchy–Schwarz therefore gives \(\mathcal K w\le15e^{-Y/2}\).

Now \(S=.01+2.6w\) is a supersolution: \(e^{2.6w}\le1+13w\) on the stated range and
\[
 \mathcal K e^S\le 1.011[2.5w+195e^{-Y/2}]<.01+2.6w .
\]
The ordinary root has mass at most 2.30 and \(\int w d\nu_0\le4.60Ye^{-Y}\). The distinguished root has mass at most 1.53 and \(\int w d\nu_1\le(2.07+1.52Y)e^{-Y}\). In each case \(\int (e^S-1)d\nu_i\le.011\int d\nu_i+13.15\int w d\nu_i<1/5\). This covers every remaining height.
