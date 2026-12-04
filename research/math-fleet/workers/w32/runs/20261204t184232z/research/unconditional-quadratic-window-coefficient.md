# An unconditional obstruction for quadratic fixed-field norm coefficients

For **every** quadratic extension \(K/F\) with a physical real place becoming complex, let \(\mathcal E(K/F)\) denote the fixed-field coefficient
\[
 \mathcal E=2^{1-t}(2/\pi)^r(3/\pi)^c
 \sqrt{\frac{|\Delta_K|}{|\Delta_F|}}\,
 \frac{\sqrt{\kappa_K E_{\rm in} E_{\rm ram}}}{\sqrt\pi\,\kappa_F}.
 \tag{1}
\]
Here \(r\ge1\) counts complexified real base places, \(s\) real split places, \(c\) complex base places, \(d=[F:\mathbb Q]=r+s+2c\), and \(t\) finite ramified primes of \(F\). The factors \(E_{\rm in}=\prod_{p\ {\rm inert}}(1-Np^{-2})^{-1}\) and \(E_{\rm ram}=\prod_{p\ {\rm ramified}}(1-Np^{-1})^{-1}\) are as in the fixed-field theorem, with \(\kappa_L=\operatorname{res}_{z=1}\zeta_L(z)\). These coefficients control the complete regular-window constructions and their fixed congruence refinements as in companion blobs 85cff22698fa9725ed31b4597cf7f354b17f4901 and b38ab2db63e923b703afd819d74470d90469ee60.

For **any** sequence of these extensions with \(d\to\infty\),
\[
 \liminf \frac{\log\mathcal E}{d}\ \ge\ 0.575477272678\ldots.
 \tag{2}
\]
For CM extensions the unconditional bound improves to \(1.494415805882\ldots\). Moreover \(\inf_{K/F}\mathcal E(K/F)>0\), even when the degree stays bounded. These statements require neither bounded root discriminants nor a generalized Brauer–Siegel equality for either sequence. The stronger rates from the previous note remain available under its additional hypotheses.

## Class and regulator cancellation

Write \(E_F,E_K\) for unit groups, \(E^1=\ker(N:E_K\to E_F)\), and \(w_K=|\mu_K|\). Use standard archimedean unit logs, real logarithms of absolute values at real places and twice those logarithms at complex places. In a split pair of \(K\)-places the local logs add under norm to the corresponding \(F\)-log. At a complexified real place the single complex log is already the norm's real log. Thus the archimedean log norm is surjective on the real log hyperplanes. On free unit lattices its image has finite index since it contains the logs of squares of \(E_F\).

Define \(R_{\rm rel}\) as the absolute determinant of a basis of the log image of \(E^1\), keeping one weighted log coordinate for each of the \(s+c\) split pairs. If there are no split pairs use determinant \(1\). At a split pair the second relative coordinate is the negative of the first. The unit-log kernel of norm on lattices equals the log image of \(E^1\), since \(F\) has a real place, hence roots of unity \(\{\pm1\}\), and a unit norm is positive at the physical place. Every root of unity of \(K\) has relative norm one, also by the physical embedding. Furthermore
\[
 R_K=R_F\,\frac{[E_F:N E_K]}{2}\,R_{\rm rel}.
 \tag{3}
\]
To see the determinant normalization, omit the physical row in both absolute regulators. In the remaining \(K\) log coordinates replace each split pair by its sum and its first component. These transformations have determinant of absolute value one. The projection onto the norm coordinates now has kernel with the chosen \(s+c\) coordinates. Choose kernel and image lattice bases and lift the image basis. The resulting block determinant equals \(R_{\rm rel}\) times the regulator of the image lattice. The index of that lattice in \(\log E_F\) is \([E_F:N E_K]/2\), as \(-1\notin N E_K\). This proves (3).

Lemmermeyer's strongly ambiguous class number formula, Theorem 1, shows that
\[
 h_K\ge h_F\,\frac{2^{t+r-1}}{[E_F:N E_K]}.
\]
Its ramified places include the \(r\) complexified real places. Multiplying by (3) eliminates the unit index:
\[
 \frac{h_KR_K}{h_FR_F}\ge 2^{t+r-2}R_{\rm rel}.
 \tag{4}
\]
The formula and its use of strongly ambiguous classes are documented here. https://arxiv.org/pdf/1309.1071

The analytic class number formula with the stated regulator convention is
\[
 \kappa_L=\frac{2^{r_1(L)}(2\pi)^{r_2(L)}h_L R_L}
                {w_L\sqrt{|\Delta_L|}}.
\]
The signatures are \(F=(r+s,c)\), \(K=(2s,r+2c)\), and \(w_F=2\). Substituting (4) gives
\[
 \frac{\kappa_K}{\kappa_F}\ge
 \frac{2^{s+t-1}(2\pi)^{r+c}}{w_K}
 R_{\rm rel}\sqrt{\frac{|\Delta_F|}{|\Delta_K|}}.
\]
Consequently (1) yields
\[
 \mathcal E^2\ge
 \frac{2^{1-t}}{\pi}(8/\pi)^r2^s(18/\pi)^c
 \frac{R_{\rm rel}}{w_K}\,
 \frac{\sqrt{|\Delta_K|/|\Delta_F|}}{\kappa_F}
 E_{\rm in}E_{\rm ram}.
 \tag{5}
\]
Write \(|\Delta_K|=|\Delta_F|^2 N_{F/\mathbb Q}\mathfrak D_{K/F}\). Each ramified prime of norm \(q\) contributes at least \(\sqrt q\) to the square root of the relative discriminant norm. Together with its factor \(1/2\) and its ramified Euler factor this is at least \(\sqrt q/[2(1-1/q)]\ge1\). The inequality follows immediately for \(q\ge4\), and by substitution at \(q=2,3\). Also \(E_{\rm in}\ge1\). We obtain the finite, unconditional inequality
\[
 \boxed{\mathcal E^2\ge
 \frac2\pi(8/\pi)^r2^s(18/\pi)^c
 \frac{R_{\rm rel}}{w_K}\frac{\sqrt{|\Delta_F|}}{\kappa_F}.}
 \tag{6}
\]
This step avoids the need to approximate the residue of the larger field from below.

## An elementary lower bound for the relative regulator

Set
\[
 H_\infty=(S^1)^r\times(\mathbb R^\times)^s\times(\mathbb C^\times)^c.
\]
This parametrizes norm-one factors at each place: in a split pair a multiplier \(u\) acts by \((u,u^{-1})\). Normalize the compact angles and signs to Haar probability. Use Lebesgue measure \(d\log|u|\) in each real split factor and \(d(2\log|u|)\) in each complex split factor. Then
\[
 \operatorname{vol}(H_\infty/E^1)=R_{\rm rel}/w_K.
\]
Indeed the projected log lattice has the determinant just defined, the compact fibers have volume one, and its finite kernel is exactly \(\mu_K\). Equivalently, first quotient by the torsion, then take any fundamental parallelepiped for the log lattice with the resulting compact fiber.

Consider the following open product box in \(H_\infty\).
* At a complexified real place take an angle interval of length \(1\), of mass \(1/(2\pi)\).
* At a real split place take positive sign and a log interval of length \(1/2\), of mass \(1/4\).
* At a complex split place take intervals of length \(1/2\) in both \(\log|u|\) and the angle. The weighted-log interval has length \(1\), so the mass is \(1/(4\pi)\).

This box injects into \(H_\infty/E^1\). Otherwise the quotient of two distinct points would be the archimedean image of a nontrivial relative unit \(\epsilon\). At a complexified real place the contribution to \(|N_{K/\mathbb Q}(\epsilon-1)|\) is \(2-2\cos\theta<1\) since \(|\theta|<1<\pi/3\). At a split real place it is \(2\cosh x-2<1\) for \(|x|<1/2\). At a split complex place it is \((2\cosh x-2\cos\theta)^2<1\) for \(|x|,|\theta|<1/2\). In the last bound, \(2(\cosh(1/2)-\cos(1/2))=4\sum_{j\ge0}(1/2)^{4j+2}/(4j+2)!<1\), for instance by a geometric tail bound. At every place these bounds follow directly by taking the absolute norm of the differences of the two reciprocal coordinates. Thus the nonzero algebraic integer \(\epsilon-1\) would have absolute field norm less than one. This contradiction proves the injection. It follows that
\[
 R_{\rm rel}/w_K\ge (2\pi)^{-r}4^{-s}(4\pi)^{-c}.
 \tag{7}
\]
The argument supplies an elementary bound for the exact regulator normalization needed in (6), including the compact unit-circle and sign factors.

## The unconditional base residue upper bound

Put \(g_F=\log\sqrt{|\Delta_F|}\). For any sequence \(d\to\infty\),
\[
 \liminf\frac{g_F-\log\kappa_F
                  -(r+s)B_R-c B_C}{d}\ge0,
 \qquad
 B_R=\gamma/2+1/2+\log(2\sqrt\pi),\quad
 B_C=\gamma+\log(4\pi).
 \tag{8}
\]
Here \(\gamma\) is Euler's constant.

To prove (8), first pass to a subsequence where \(g_F/d\to L\) in the extended nonnegative reals. If \(L<\infty\), pass further to obtain limits of the signature proportions and the counts per \(d\) of primes of each norm \(q\). Such subsequences exist by the degree bound on each prime count. Also \(g_F/d\) stays bounded below away from zero as \(d\to\infty\), by the classical Minkowski discriminant bound, so these are asymptotically exact families in genus normalization. Write \(\alpha_q\) for the finite prime count limits per degree. The **unconditional upper bound** in Tsfasman–Vlăduţ, Theorem 7.1, gives \(\limsup(\log\kappa_F)/d\le\sum\alpha_q\log(q/(q-1))\). Their unconditional Proposition 3.1 gives
\[
 L\ge\sum_q\alpha_q W(q)
  +\lim\frac{(r+s)B_R+c B_C}{d},
 \qquad W(q)=2\log q\sum_{m\ge1}(q^m+1)^{-1}.
\]
For \(q=2\), the first two terms give \(W(2)\ge2\log 2(1/3+1/5)>\log2\). For \(q\ge3\), summing the bound \(q^m+1\le q^m(1+1/q)\) gives
\[
 W(q)\ge\frac{2q\log q}{(q+1)(q-1)}
 \ge\frac1{q-1}\ge\log(q/(q-1)).
\]
This proves (8) for finite \(L\). If \(L=\infty\), all normalized finite and infinite place densities per genus are zero since each place count is at most \(d\). Theorem 7.1 then gives \(\limsup(\log\kappa_F)/g_F\le0\), whence \((g_F-\log\kappa_F)/d\to+\infty\). These two subsequence arguments imply (8) in general. The inputs are Theorem 7.1 on printed page 43 and Proposition 3.1 on printed page 22. https://arxiv.org/pdf/math/0205129

## Result and range

Combining (6)–(8) bounds \(2\liminf(\log\mathcal E)/d\) from below by the minimum of
\[
 B_R+\log(4/\pi^2),\qquad B_R-\log2,\qquad
 \frac{B_C+\log(9/(2\pi^2))}{2}.
\]
They are respectively \(1.1509545453565\ldots,\ 1.3609727753754\ldots,\ 1.1614287684741\ldots\), proving (2). In the CM case \(r=d,s=c=0,\ R_{\rm rel}=1\) exactly, and \(\log w_K=o(d)\) since \(\varphi(w_K)\le 2d\) and \(\varphi(m)\ge\sqrt{m/2}\). The latter follows prime-power by prime-power, with the sole factor below one in \(\varphi(m)^2/m\) coming from the exact power \(2^1\). Formula (6) gives the stated CM lower rate \((B_R+\log(8/\pi))/2\).

Finally, assume there were a sequence with \(\mathcal E\to0\). Its degrees must stay bounded along a subsequence by (2). If \(|\Delta_F|\to\infty\), Theorem 7.1 on that asymptotically bad fixed-degree subsequence gives \(g_F-\log\kappa_F\to+\infty\), and (6)–(7) contradict the assumption. If \(|\Delta_F|\) stays bounded, Hermite finiteness leaves only finitely many base fields and finitely many signature choices. Their positive factors in (6)–(7) give a common positive lower bound independent of \(K\). This proves \(\inf\mathcal E>0\).

These conclusions exclude driving the individual regular fixed-field leading coefficients to zero. They do not give uniform error bounds for the fixed-field norm-element or orientation asymptotics, so a construction that samples varying fields before these asymptotics take effect remains open. Nor do they bound unrestricted planar sets. This is an ordinary mathematical proof.