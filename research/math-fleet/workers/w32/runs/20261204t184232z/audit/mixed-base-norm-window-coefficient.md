# Quadratic relative-norm windows over a base with complex places

Fix a quadratic extension \(K/F\). Of the real places of \(F\), let \(r\ge1\) become complex and \(s\) split in \(K\). Let \(c\) be the number of complex places of \(F\), and \(d=r+s+2c\). Choose one of the \(r\) physical complex embeddings of \(K\). At that embedding the relative norm is the actual squared Euclidean norm and the embedding of \(F\) distinguishes different norm values. The signature of \(K\) is \((2s,r+2c)\).

The following extends the fixed-field norm and orientation counts in companion blobs 4c42d851ddabca22d55d121e3eb9ea3792044efa, 33b6757716660a9e5963d43daf499cdc5a55d7f4 and fd163aa6d2bec6c46bb76b65a30b78a12fe1626d. We give the Haar-volume calibration and the additional angle factors explicitly. This is an ordinary mathematical deduction.

## The fixed-field coefficient

Write \(t\) for the number of finite ramified primes of \(F\) and
\[
 A=\frac{1}{\sqrt\pi}\sqrt{\kappa_K
    \prod_{\mathfrak p\ {\rm inert}}(1-N\mathfrak p^{-2})^{-1}
    \prod_{\mathfrak p\ {\rm ramified}}(1-N\mathfrak p^{-1})^{-1}},
 \qquad \kappa_L=\mathop{\rm res}_{z=1}\zeta_L(z).
\]
Use ordinary real Lebesgue measure in each real coordinate and ordinary planar area in each complex coordinate of \(F_\infty\). In its permissible region
\[
 \Omega=(\mathbb R_{>0})^r\times(\mathbb R^\times)^s\times(\mathbb C^\times)^c
\]
the density constant for distinct **integral** relative norm elements is
\[
 L_{K/F}=\frac{2^c}{\sqrt{|\Delta_F|}}\,2^{1-t}\,\frac A{\kappa_F}.
 \tag{1}
\]
Precisely, on each bounded Jordan-measurable \(C\subset\Omega\) whose closure avoids coordinate zero, the count in \(T^2C\) is \(L_{K/F}|C|T^{2d}/\sqrt{\log(T^{2d})}+o_{K,F,C}(T^{2d}/\sqrt{\log(T^{2d})})\).

Here is a calibration which includes complex arguments, all real signs and torsion. Let \(J=F_\infty^\times\), \(J^1=\ker|\mathrm N_{F/\mathbb Q}|\), and \(H^1=J^1\cap\Omega\). Each complex coordinate contributes the **square** of its complex modulus to the absolute norm. Normalize \(x\in J\) to shape \(x/|\mathrm N x|^{1/d}\). The compact unit phases \((S^1)^c\) are part of this shape. The subgroup \(H^1\) has index \(2^r\) in \(J^1\). Write \(E=O_F^\times\) and \(V=E\cap N_{K/F}K^\times\). Squares of units belong to \(V\), and \(V\subset H^1\). Both \(J^1/E\) and \(H^1/V\) are compact by Dirichlet's theorem. For the same Haar measure restricted from \(J^1\),
\[
 \frac{\operatorname{covol}_{H^1}(V)}
      {\operatorname{covol}_{J^1}(E)}
 =\frac{[E:V]}{2^r}.
 \tag{2}
\]
This follows by factoring the volume of \(J^1/V\) in the two ways. Full unit groups act freely by multiplication on the nonzero archimedean group. In particular (2) already accounts for torsion. The physical real place gives \(\mu_F=\{\pm1\}\) and positivity there excludes \(-1\) from \(V\). There is no additional root-of-unity divisor.

For an ordinary principal ideal, the generator shapes form one \(E\)-coset. Ideals admitting a field-norm generator similarly give one \(V\)-coset of such generators. The former ideal count has radial coefficient \(\kappa_F/h_F\). The latter count, among integral ideal norms, has coefficient \(A/g\), with the factor \(1/\sqrt{\log X}\), where
\[
 g=|\mathrm{Cl}_K/(1-\iota)\mathrm{Cl}_K|
   =\frac{h_F\,2^{t+r-1}}{[E:V]}.
 \tag{3}
\]
Here \(\iota\) is the nonidentity \(F\)-automorphism. The ambiguous class number formula counts the \(r\) real ramified places and the \(t\) finite ones. A complex base place contributes to neither count. These ideal statements and the integral split-prime allocation criterion are unchanged from the companion proofs.

The shape equidistribution uses the complete group \(H^1/V\). On principal norm ideals evaluate a character of this group at the normalized shape of a norm generator. It is well-defined, and extends through the finite ideal quotient as in the companion. Pull back via ideal norm to \(K\). At a complex base place the relative norm on \(K_\infty^\times\) is the product map from \((\mathbb C^\times)^2\) onto \(\mathbb C^\times\), including its argument. At real split places it is surjective onto both signs. At real complexified places it is squared modulus onto positive values. Thus weak approximation and invariance under positive real scaling show that every nontrivial shape character gives an infinite type which is not a pure absolute-norm power. The same fixed-character Hecke series factorization and contour bound as in the companion gives Haar distribution. For the full principal ideals one likewise has ordinary principal-ideal shape distribution, or obtains the calibrated full-generator count by counting lattice points in a shape fundamental region.

In radial norm \(y\) and shape \(z\), multiplicative Haar measure is \(dy/y\) times a common Haar measure on \(J^1\). Ordinary additive Lebesgue measure is a fixed multiple of \(dy\,dz\), because the multiplication Jacobian is \(y\), including the complex coordinates. For any shape test the sum over generators in one ideal averages to the unfolded shape integral divided by the covolume of its unit subgroup. The ratio of compatible-generator density to full-generator density, after removing the logarithm, is consequently
\[
 \frac{A/g}{\kappa_F/h_F}\frac{2^r}{[E:V]}
  =2^{1-t}\frac A{\kappa_F}.
\]
The full-generator lattice density is \(2^c/\sqrt{|\Delta_F|}\). This proves the calibration (1). For distinct actual integral norms, use the same finite split-prime class coupons and saturation as in the companion. This correction concerns finite ideals and the automorphism \(\iota\) in any signature. The number of generators in a fixed bounded dilation over one ideal is \(O_{K,F}((1+\log^+(X/N\mathfrak a))^{r+s+c-1})\), by counting log-unit lattice points in a bounded simplex of that scale, with torsion multiplicity at most two; angles can only reduce this count. Partial summation preserves the logarithmic saving for the exceptional missing coupons. This estimate and the radial norm count also give uniform small-radial tails for fixed bounded shapes. After controlling these tails, compact-away-from-zero approximation yields the corresponding upper bound and asymptotic for bounded Jordan regions meeting coordinate zero.

The primary analytic inputs are M. D. Coleman's fixed-field Hecke/Frobenian contour and divisibility theorems, and the algebraic input is F. Lemmermeyer's ambiguous class number formula, Theorem 1.
https://eprints.maths.manchester.ac.uk/297/1/HooleyHuxleyII.pdf
https://eprints.maths.manchester.ac.uk/299/1/HooleyHuxleyIII.pdf
https://arxiv.org/pdf/1309.1071

## Actual regular windows

The archimedean relative norm-one group is
\[
 (S^1)^r\times(\mathbb R^\times)^s\times(\mathbb C^\times)^c.
\]
At each complex base place its element \(u\) multiplies the two coordinates by \(u\) and \(u^{-1}\). Relative norm-one units have rank \(s+c\): subtract the unit ranks of \(F\) and \(K\), since the norm of \(O_K^\times\) contains the squares in \(O_F^\times\). Their log-moduli form a full lattice in the \(s+c\) noncompact directions by Dirichlet's unit lattice and the finite-index image under norm. Hence their quotient in this archimedean group is compact. The map \(y\mapsto y/\iota y\) is onto the full group, including both real signs and all complex phases. The principal-prime orientation test \(f([y/\iota y])\) is invariant under all field units and nonzero real scalar dilations. Frączyk–Szumowicz Lemma 7.2 therefore supplies the required positive-density prime coupons in every fixed orientation ball. The integral ideal switches, exceptional generator estimate, local-section argument and fixed Minkowski-lattice endpoint rounding from companion fd163aa6d2bec6c46bb76b65a30b78a12fe1626d apply with these extra factors. In particular at a split complex place the product has local sections on \(\mathbb C^\times\), by fixing one nonzero factor. https://arxiv.org/pdf/1810.11110

Thus complete bounded regular windows with Jordan boundaries and with a Jordan-measurable relative norm image realized by interiors have the actual leading coefficient \(L_{K/F}\) times their output volume when normalized by \(T^{2d}/\sqrt{\log(T^{2d})}\). This counts realized physical squared distances. The physical embedding of \(F\) is injective.

For the regular construction take products of unit disks at the complexified real places, unit diamonds \(|x|+|y|\le1\) at real split places, and \(|z|+|w|\le1\) at complex base places. Divide the physical disk into opposite open imaginary half-disks. The two full lattice masks are disjoint and have exactly equal counts under negation. The physical output of their difference has every squared radius in \((0,4)\). At other places the output has the entire interior of the full product-difference image, with boundary of measure zero. Write \(n_T\) for one color count and \(D_T\) for the number of distinct cross distances. The sharp continuous ratio from blob 91197e647b4071d4a5fe05a4f3b7858800289eb2 is \((4/\pi)^r(6/\pi)^c\) relative to the whole input volume. Also \(\operatorname{covol}(O_K)=2^{-(r+2c)}\sqrt{|\Delta_K|}\). Consequently
\[
 \lim_{T\to\infty}\frac{D_T\sqrt{\log n_T}}{n_T}=2\mathcal E,\qquad
 \mathcal E=2^{1-t}(2/\pi)^r(3/\pi)^c
             \sqrt{\frac{|\Delta_K|}{|\Delta_F|}}\frac A{\kappa_F}.
 \tag{4}
\]
The extra factor \(2\) pays for the physical half-window. Arbitrary fully correlated regular masks have continuous ratio at least the product constant; for interior-realizing masks the orientation result transfers this lower bound to their actual coefficient, with the color-volume normalization appropriate to those masks.

## Growing families under explicit residue hypotheses

Assume bounded root discriminants of \(K_i\), degree \(d_i=[F_i:\mathbb Q]\to\infty\), and the generalized Brauer–Siegel residue identities for both \(K_i\) and \(F_i\) on asymptotically exact subsequences. For example, the unconditional theorem of Tsfasman–Vlăduţ, Theorem 7.3, applies when both are asymptotically good towers of almost normal fields. The classical basic inequality below is unconditional.

Extract a subsequence with limits of signature proportions and the joint numbers per \(d_i\) of split, inert and ramified primes of each norm \(q\). Write \(a_q,b_q,c_q\) for these local limits, \(\alpha_q=a_q+b_q+c_q\), and \(L=\lim\log|\Delta_{F_i}|/(2d_i)\). With \(\ell(q)=-\log(1-1/q)\), the two assumed residue identities express the respective limits as \(\sum_q\alpha_q\ell(q)\) and \(\sum_q[(2a_q+c_q)\ell(q)+b_q\ell(q^2)]\). The inert Euler product has normalized log limit \(\sum b_q\ell(q^2)\) by summability. Bounded root discriminant yields \(\log N\mathfrak D_{K_i/F_i}=O(d_i)\), so the number of ramified primes of norm \(>B\) is \(O(d_i/\log B)\). This controls both \(t_i/d_i\) and the ramified Euler product tails. The cost of the relative discriminant per \(d_i\) is at least \(\sum c_q\log q\) in the lower limit.

The local cancellations in (4) are identical to those proved in blob 91de8bf0d38d4da080cdca5e2881253294037fd7 regardless of signature. Inert primes leave \(-b_q\log(1+1/q)\). The finite ramification loss after reserving half of the relative discriminant is at most \(c_q\log(1+1/q)\), from \(2\sqrt q\le q+1\). Thus the lower bound per absolute degree is
\[
 \liminf\frac{\log\mathcal E_i}{d_i}\ge
 \lim\frac{r_i\log(2/\pi)+c_i\log(3/\pi)}{d_i}
       +L-\sum_q\alpha_q\log(1+1/q).
\]
Tsfasman–Vlăduţ Proposition 3.1 gives \(L\ge\sum_q\alpha_q W(q)+((r+s)/d)B_R+(c/d)B_C\), with limiting signature ratios understood, where
\[
 B_R=\gamma/2+1/2+\log(2\sqrt\pi),\qquad
 B_C=\gamma+\log(4\pi),\qquad
 W(q)=2\log q\sum_{m\ge1}(q^m+1)^{-1}.
\]
Here \(W(q)\ge2\log(q)/(q+1)>\log(1+1/q)\) for \(q\ge2\), since \((1+1/q)^{q+1}\le(3/2)^3<4\le q^2\). The result is a convex combination with weights \(r/d,s/d,2c/d\) of \(B_R+\log(2/\pi),B_R,(B_C+\log(3/\pi))/2\), respectively. The last is the smallest. Therefore
\[
 \liminf_{i\to\infty}\frac{\log\mathcal E_i}{d_i}
 \ \ge\ \frac{\gamma+\log 12}{2}
 =1.531061\ldots.
\]
This concerns the individual fixed-field leading coefficients. The estimates provide no field-uniform threshold for their asymptotics, leaving sparse masks and degree-growing preasymptotic windows outside the conclusion. https://arxiv.org/pdf/math/0205129
