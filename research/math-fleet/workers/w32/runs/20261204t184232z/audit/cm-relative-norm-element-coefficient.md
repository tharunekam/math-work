# CM relative norm elements in product boxes: the coefficient and the analytic bridge

Status: independently reviewed ordinary proof using the fixed-field Hecke/Frobenian analytic theorem stated in §4; not Lean-verified and not an upstream submission. No novelty claim is made. This note supplies the element-versus-ideal and unit accounting, an all-size construction criterion, and an exact bipartite half-product-disk realization. Every field-asymptotic assertion is for a fixed field.

## 1. Statement and notation

Let \(K/F\) be a fixed quadratic CM extension, \(F\) totally real of degree \(d\), and \(c\) complex conjugation. Let \(t\) be the number of finite primes of \(F\) ramified in \(K\). Write
\[
 \kappa_L=\operatorname*{res}_{s=1}\zeta_L(s),\qquad
 E_{\rm in}=\prod_{\mathfrak p\ {\rm inert}}
        (1-N\mathfrak p^{-2})^{-1},\qquad
 E_{\rm ram}=\prod_{\mathfrak p\ {\rm ramified}}
        (1-N\mathfrak p^{-1})^{-1}.
\]
The first product converges absolutely; the second is finite.

Define the actual integral norm-element count
\[
 \mathcal N_{K/F}(T)=
 \#\{\alpha\in O_F:\ 0<\sigma(\alpha)\le T\text{ for every }\sigma:F\hookrightarrow\mathbb R,\
        \alpha=x\,c(x)\text{ for some }x\in O_K\}.
\]
The formula proved below using fixed-field Hecke/Frobenian counting is
\[
 \mathcal N_{K/F}(T)\sim
 C_{K/F}\frac{T^d}{\sqrt{\Delta_F}\sqrt{\log(T^d)}},
 \qquad
 C_{K/F}=
 2^{1-t}\frac{\sqrt{\kappa_K E_{\rm in}E_{\rm ram}}}
                  {\sqrt\pi\,\kappa_F}.
 \tag{1}
\]
The logarithm is \(\log(T^d)\). Using \(\log T\) instead would divide the displayed coefficient by \(\sqrt d\).

For centered product disks there is no further bounded-representation issue: if \(\alpha=x\,c(x)\), then
\[
 |\tau(x)|^2=\sigma(\alpha)
\]
at every compatible pair of embeddings. Thus every integral representation of an \(\alpha\) counted in (1) already lies in the product disk of radius \(\sqrt T\). Arbitrary windows do not have this automatic property.

## 2. Exact ideal Euler product

Let \(\mathscr N=N_{K/F}I_K\), where \(I_L\) is the group of fractional ideals of \(L\). The integral ideals belonging to \(\mathscr N\) are exactly those whose valuations at inert primes are even. Their Dirichlet series is
\[
 B(s)=
 \prod_{\mathfrak p\ {\rm split}}(1-q^{-s})^{-1}
 \prod_{\mathfrak p\ {\rm inert}}(1-q^{-2s})^{-1}
 \prod_{\mathfrak p\ {\rm ramified}}(1-q^{-s})^{-1},
 \quad q=N\mathfrak p.
\]
Comparing the three splitting types separately gives the exact identity
\[
 B(s)^2=\zeta_K(s)
 \prod_{\mathfrak p\ {\rm inert}}(1-q^{-2s})^{-1}
 \prod_{\mathfrak p\ {\rm ramified}}(1-q^{-s})^{-1}.
 \tag{2}
\]
Consequently fixed-field Selberg–Delange gives
\[
 \#\{\mathfrak a\subset O_F:\mathfrak a\in\mathscr N,\ N\mathfrak a\le X\}
 \sim A\frac X{\sqrt{\log X}},\qquad
 A=\frac{\sqrt{\kappa_K E_{\rm in}E_{\rm ram}}}{\sqrt\pi}.
 \tag{3}
\]
Equation (3) counts ideals. It is not yet (1).

## 3. The finite quotient selecting norm-compatible principal ideals

Put
\[
 H=(1-c)\operatorname{Cl}_K,\quad
 G=\operatorname{Cl}_K/H,\quad g=|G|,\quad
 V=O_F^\times\cap N_{K/F}K^\times,\quad
 v=[O_F^{\times,+}:V].
\]
Since \(K/F\) is CM, \(V\subset O_F^{\times,+}\). Also \(V\) contains all squares of units, so \(v\) is finite.

For \(\mathfrak a\in\mathscr N\), choose a fractional ideal \(I\) of \(K\) with \(NI=\mathfrak a\). The class of \(I\) in \(G\) is independent of the choice: a fractional ideal of norm one is \(J/c(J)\). Thus there is an exact sequence
\[
 1\longrightarrow N P_K
 \longrightarrow \mathscr N
 \longrightarrow G
 \longrightarrow1,
 \tag{4}
\]
where \(P_K\) denotes principal fractional ideals. The kernel consists precisely of ideals possessing a totally positive generator which is a field norm.

For each integral ideal \(\mathfrak a\in NP_K\), its field-norm generators form exactly one coset \(\alpha_{\mathfrak a}V\). They are integral because the ideal is integral. This distinguishes the unit group \(V\) of global field norms from the potentially smaller group \(N O_K^\times\).

For \(\chi\in\widehat G\), viewed as a \(c\)-invariant ideal-class character of \(K\), define
\[
 B_\chi(s)=\sum_{\mathfrak a\in\mathscr N,\ \mathfrak a\subset O_F}
       \chi(I_{\mathfrak a})(N\mathfrak a)^{-s}.
\]
The same prime-by-prime comparison as in (2) gives
\[
 B_\chi(s)^2=L_K(s,\chi)
 \prod_{\mathfrak p\ {\rm inert}}
      (1-\chi(Q)q^{-2s})^{-1}
 \prod_{\mathfrak p\ {\rm ramified}}
      (1-\chi(Q)q^{-s})^{-1}.
 \tag{5}
\]
Only the trivial \(\chi\) gives a pole at \(s=1\). Orthogonality and the analytic input in §4 therefore yield
\[
 \#\{\mathfrak a\subset O_F:\mathfrak a\in NP_K,\ N\mathfrak a\le X\}
 \sim \frac A g\frac X{\sqrt{\log X}}.
 \tag{6}
\]
A factor \(1/h_K\) would be incorrect here.

## 4. The fixed-character analytic input, stated explicitly

The analysis uses the usual fixed-number-field Hecke Selberg–Delange contour implication:

* A Dirichlet series with Euler factorization
  \(L_K(s,\psi)^{1/2}J_\psi(s)\), with \(J_\psi\) holomorphic in \(\Re s>1/2\) apart from finitely many harmless local factors, has the \(X/\sqrt{\log X}\) term only when \(\psi\) is principal.
* For each fixed nonprincipal unitary Hecke character used here, the corresponding weighted coefficient sum is \(o(X/\sqrt{\log X})\).
* Imposing a bounded number of prime divisors from a fixed positive-density Frobenius set decreases the leading logarithmic exponent by a positive amount, with at most fixed powers of \(\log\log X\).

These statements require no uniformity in the field or in an unbounded set of characters. For the first two, one uses the fixed Hecke-character zero-free region adjacent to \(\Re s=1\), polynomial vertical growth, and Mellin/Perron contour shifting. A possible fixed exceptional real zero lies strictly to the left of 1 and can be excluded by reducing the fixed zero-free constant. The principal character contributes a Hankel integral with factor \(1/\Gamma(1/2)=1/\sqrt\pi\). Smooth weights are removed using domination by the positive coefficient series (2). A nontrivial archimedean character below cannot be a norm-power character with a displaced pole.

A primary source for this contour framework and the finite-valued Frobenian version is M. D. Coleman, *The Hooley-Huxley contour method for problems in number fields III: Frobenian functions*, J. Théor. Nombres Bordeaux 13 (2001), 65–76. Theorem 1 gives the logarithmic expansions; its proof writes the needed products of Hecke L-functions and treats the local singularity; Corollaries 2–3 discuss relative norm ranges and principal norm ideals. The formula (1) is not quoted verbatim from that paper: the additional unit and positive-box reduction is given here.
Primary author PDF:
https://eprints.maths.manchester.ac.uk/299/1/HooleyHuxleyIII.pdf

For the prime-coupon estimate in §7, a more direct primary reference is Coleman, *The Hooley–Huxley contour method for problems in number fields II: factorization and divisibility*, Mathematika 49 (2002), 201–225, Theorem 1 and §2.3. It treats \(\theta(\mathfrak a)z^{\omega_{\mathcal P}(\mathfrak a)}\) for Frobenius multiplicative \(\theta\). The logarithmic exponent for a coupon set of density \(\delta\) is \(1/2-\delta+\delta z\); extracting any fixed finite collection of coefficients in \(z\) leaves exponent \(1/2-\delta\) and a fixed polynomial in \(\log\log X\).
Primary author PDF:
https://eprints.maths.manchester.ac.uk/297/1/HooleyHuxleyII.pdf

These functions are multiplicative on coprime ideals; they need not be completely multiplicative. In particular, the norm-ideal indicator has local values 1 at even powers of an inert prime and 0 at odd powers. This parity restriction is retained in the Euler factors and in the Frobenian application. A finite-monoid formulation can assign the identity state at even powers and an absorbing zero state at odd powers without requiring prime-power values to be powers of the prime value.

### Why the needed angular characters are legitimate Hecke characters

Let
\[
 \mathcal H=\{(z_1,\ldots,z_d)\in\mathbb R^d:\sum z_i=0\},\qquad
 \Lambda_V=\log V\subset\mathcal H.
\]
A character of \(\mathcal H/\Lambda_V\) has the form
\(\exp(i\langle u,z\rangle)\), with \(u\in\mathcal H\) annihilating \(\Lambda_V\).
For \(\mathfrak a\in NP_K\), evaluate it on
\[
 \log\sigma(\alpha_{\mathfrak a})
       -\frac{\log N\mathfrak a}{d}(1,\ldots,1).
\]
This is independent of the norm-compatible generator, because the generators differ by \(V\).

The resulting character of \(NP_K\) extends to \(\mathscr N\); the quotient is the finite group \(G\). Pull the extension back through ideal norm to \(I_K\). On a principal ideal \((x)\) its value is
\[
 \exp\!\left(i\sum_j u_j\log|\tau_j(x)|^2\right).
 \tag{7}
\]
It is therefore a unitary Hecke character, trivial on units in the required sense and invariant under \(c\). The Euler comparison (5) works for it as well. If \(u\ne0\), the infinity type is nontrivial. Because \(\sum u_j=0\), it is not a pure power of absolute norm, so its Hecke L-function has no pole on the line \(\Re s=1\).

It follows by Fourier approximation that the norm-compatible ideal generators in (6) are equidistributed on \(\mathcal H/\Lambda_V\). Jointly with \(N\mathfrak a/X\) in any compact subinterval of \((0,1]\), the limiting measure is normalized Haar measure times Lebesgue measure. Only finitely many characters at a time are needed for this weak equidistribution.

## 5. From ideals to positive elements: exact unit-lattice factor

Set \(X=T^d\). For an ideal of norm \(x\le X\), the admissible logarithmic shapes of a generator in \((0,T]^d\) form
\[
 S_{\log(X/x)}
 =\{z\in\mathcal H:z_j\le \log(X/x)/d\ \hbox{for every }j\}.
\]
Averaging its number of lattice translates over the torus modulo \(\Lambda_V\) gives
\(\operatorname{vol}_{\mathcal H}(S_{\log(X/x)})/\operatorname{covol}\Lambda_V\).

The elementary logarithmic change of variables
\[
 \log\alpha=(y/d)(1,\ldots,1)+z
\]
has Jacobian \(d\alpha=e^y\,dy\,dz/\sqrt d\). Integrating over the positive unit box shows
\[
 \int_0^\infty e^{-w}\operatorname{vol}_{\mathcal H}(S_w)\,dw=\sqrt d.
 \tag{8}
\]
Thus (6) and angular equidistribution count positive field-norm elements with leading term
\[
 \frac A g\,\frac{\sqrt d}{\operatorname{covol}\Lambda_V}
 \frac X{\sqrt{\log X}}.
 \tag{9}
\]

For completeness, put \(s=[O_F^\times:O_F^{\times,+}]\). With the conventional regulator \(R_F\),
\[
 \operatorname{covol}\log O_F^{\times,+}
  =\sqrt d\,R_F\,s/2,\qquad
 \operatorname{covol}\Lambda_V
  =v\sqrt d\,R_F\,s/2.
\]
Equivalently, the analytic class-number formula and
\(h_F^+=2^d h_F/s\) give
\[
 \frac{\sqrt d}{\operatorname{covol}\Lambda_V}
 =\frac{h_F^+}{v\,\kappa_F\sqrt{\Delta_F}}.
 \tag{10}
\]

The ambiguous-class formula is
\[
 g=|\operatorname{Cl}_K^c|
   =h_F\frac{2^{t+d-1}}{[O_F^\times:V]}.
\]
Here all \(d\) real places ramify, while \(t\) counts only finite ramified primes. It gives the exact cancellation
\[
 \frac{h_F^+}{g\,v}=2^{1-t}.
 \tag{11}
\]
Primary reference: F. Lemmermeyer, *The Ambiguous Class Number Formula Revisited*, Theorem 1:
https://arxiv.org/pdf/1309.1071

In particular, the finite-unramified case \(t=0\) has multiplier 2 in (11). Its polarized genus quotient can still have order 1, because norm ideals then occupy an index-two subgroup of the narrow ideal classes. These are different normalizations.

Equations (9)–(11) establish (1) first for positive integral elements which are field norms. The final step is integral realization.

## 6. Integral realization: a deterministic saturation criterion

Use the polarized group
\[
 \mathcal C=
 \{(I,\alpha):I\,c(I)=(\alpha),\ \alpha\gg0\}/
 \{((x),x\,c(x)):x\in K^\times\},
\]
and
\[
 T:\operatorname{Cl}_K\longrightarrow\mathcal C,\qquad
 [J]\longmapsto[(J/c(J),1)].
\]
The algebraic interface and the criterion below are independently established in the companion source blob
792611c9be8e13a112b91b18a5207cc6ef40f671.

Choose finitely many ideal classes \(C_j\) such that \(T(C_j)\) generate \(\operatorname{im}T\). Remove duplicate conjugate class orbits, and write \(o_j=\operatorname{ord}(T(C_j))\).

Suppose an integral field-norm element \(\alpha\gg0\) has, for each \(j\), at least \(o_j-1\) distinct split prime divisors \(\mathfrak p\) of \(F\), drawn from mutually disjoint collections, such that an oriented prime \(Q\mid\mathfrak p\) of \(K\) has class \(C_j\) or has the same image \(T(C_j)\). At each such prime, moving one factor from \(c(Q)\) to \(Q\) changes the polarized class by \(T(C_j)\). The choices realize every multiple modulo \(o_j\), independently over \(j\), and hence all of \(\operatorname{im}T\).

The polarized genus of a field-norm \(\alpha\) is zero. Therefore one allocation has polarized class zero; its integral ideal is \((x)\) with \(x\,c(x)=\alpha\), and integrality of the ideal forces \(x\in O_K\).

The sharper condition uses total valuations at the selected primes at least \(o_j-1\), but distinct primes suffice for the analytic argument.

This criterion holds simultaneously for every field-norm unit generator of a given ideal: the prime-divisor condition depends only on \((\alpha)\). It does not identify arbitrary field norms with integral norms one by one.

## 7. Exceptional ideals retain a logarithmic saving after element counting

The Hilbert class field of \(K\) is Galois over \(F\). For each conjugate class orbit \(\{C_j,c(C_j)\}\), the split \(F\)-primes whose primes above have that orbit form a positive-density Frobenius set. Let its density be \(\delta_j>0\).

Among norm ideals, having at most \(o_j-2\) distinct prime divisors from that set lowers the logarithmic exponent from \(1/2\) to at most \(1/2-\delta_j\), with only a fixed \(\log\log\) polynomial. This is the Frobenian application of the analytic input in §4: take the norm-ideal indicator as \(\theta\), mark distinct prime divisors from the coupon set by \(z^{\omega}\), and extract the finitely many terms with exponent at most \(o_j-2\). The inert parity indicator is multiplicative, not completely multiplicative; the local factors of §2 remain unchanged. Summing over finitely many \(j\), there are constants \(\delta>0\), \(C\), depending on the fixed extension, such that the exceptional ideal cumulative count satisfies
\[
 B_{\rm bad}(Y)\ll_{K/F}
 \frac{Y(\log\log Y)^C}{(\log Y)^{1/2+\delta}}.
 \tag{12}
\]
Shrinking \(\delta\) absorbs the loglog factor if desired. When \(\operatorname{im}T\) is trivial, there are no such exceptions.

An ideal of norm \(x\le X\) has at most
\[
 O_F\bigl((1+\log(X/x))^{d-1}\bigr)
 \tag{13}
\]
totally positive generators in the box. One must NOT replace this weight everywhere by \((\log X)^{d-1}\), which would destroy (12).

Instead split at \(x=\sqrt X\). The lower range contributes at most
\(O_F(\sqrt X(\log X)^{d-1})\), after a harmless fixed-field ideal bound.
In the upper range, partial summation and (12) bound the contribution by a constant times
\[
 \frac{(\log\log X)^C}{(\log X)^{1/2+\delta}}
 \left[X+
 (d-1)\int_{\sqrt X}^{X}
       (1+\log(X/y))^{d-2}\,dy\right].
\]
The bracket is \(O_d(X)\), because substitution \(u=\log(X/y)\) leaves an integral of \(e^{-u}(1+u)^{d-2}\). For \(d=1\), use the unweighted count directly. Therefore the exceptional ELEMENT count is
\[
 o_{K/F}(X/\sqrt{\log X}).
\]
The same weighted-tail argument justifies discarding \(x/X\) near zero in the positive-box averaging of §5. This completes the integral saturation step without losing the logarithmic saving.

Combining with §5 gives formula (1).

## 8. Checks and limits of the statement

For \(F=\mathbb Q\) and \(K\) imaginary quadratic of fundamental discriminant \(D\), \(t=\omega(D)\) and \(\kappa_K=L(1,\chi_D)\). Formula (1) becomes
\[
 2^{1-\omega(D)}
 \left[\frac{L(1,\chi_D)}{\pi}
 \prod_{p\mid D}(1-1/p)^{-1}
 \prod_{(D/p)=-1}(1-1/p^2)^{-1}\right]^{1/2},
\]
the Bernays constant for an individual primitive form. This is a consistency check against Brink–Moree–Osburn, eq.(4), not a substitute for the higher-degree proof.
Primary: https://arxiv.org/pdf/1003.1094

All error terms, coupon thresholds, unit-lattice bounds, and Hecke-character constants here may depend on the fixed field. No uniform asymptotic in growing degree, discriminant, conductor, or ray modulus has been asserted.

For a module or a congruence coset, additional local/ray factors must be computed. Formula (1) concerns the maximal order \(O_K\) and the full positive box only.

## 9. Construction criterion for every sufficiently large cardinality

Let
\[
 P_R=\{x\in O_K:|\tau_j(x)|\le R,\ 1\le j\le d\}
\]
and embed it in the plane using one complex embedding. Put
\[
 c_K=\frac{(2\pi)^d}{\sqrt{|\Delta_K|}},\qquad
 \mathcal E_{K/F}=
 \left(\frac2\pi\right)^d
 \sqrt{\frac{|\Delta_K|}{\Delta_F}}\ C_{K/F}.
\]
The ordinary complex-coordinate covolume is
\(2^{-d}\sqrt{|\Delta_K|}\), hence, for fixed \(K\),
\[
 |P_R|\sim c_KR^{2d}.
 \tag{14}
\]
Every cross difference of subsets of \(P_R\) lies in \(O_K\) and has all embedding magnitudes at most \(2R\), so
\[
 |\Delta(A,B)|\le\mathcal N_{K/F}(4R^2).
 \tag{15}
\]
The selected real embedding is injective on \(F\); different norm elements give different squared distances, and passing from positive squared distances to distances preserves cardinality.

The criterion is for every large integer \(n\), not just a subsequence of lattice-point counts. Fix any \(\eta>0\) and set
\[
 R_n=\left(\frac{2(1+\eta)n}{c_K}\right)^{1/(2d)}.
\]
For all sufficiently large \(n\), (14) gives \(|P_{R_n}|\ge2n\). Choose any \(2n\) distinct points of \(P_{R_n}\), partition them into disjoint sets \(A_n,B_n\) of size exactly \(n\), and discard all other points. By (1) and (15),
\[
 \limsup_{n\to\infty}
 \frac{|\Delta(A_n,B_n)|\sqrt{\log n}}n
 \le 2(1+\eta)\mathcal E_{K/F}.
 \tag{16}
\]
Here \(\log((4R_n^2)^d)/\log n\to1\) for the fixed field. Letting \(\eta\downarrow0\) proves that the infimum over balanced disjoint configurations has limsup at most \(2\mathcal E_{K/F}\).

Consequently, if a sequence of fields had
\(\mathcal E_{K_i/F_i}\to0\), it would give balanced disjoint sets with
\(o(n/\sqrt{\log n})\) cross distances for all sufficiently large \(n\): given a desired error, fix one field with small enough coefficient, then use its construction for every \(n\) beyond its own threshold. Equivalently choose successively larger cardinality thresholds and change fields only after the next fixed-field estimate is valid. No uniform field-asymptotic error and no control of jumps of \(|P_R|\) are needed.

Conversely, a positive lower bound for this upper-envelope coefficient alone does not prove a distance lower bound for arbitrary subsets or partitions. Their cross palettes may omit many possible norm values. The next section provides an exact realization for one explicit balanced disjoint family.

## 10. Exact cross palette for complete half-product disks

Identify \(O_K\) with its Minkowski lattice in \(\mathbb C^d\). Fix a finite Euclidean covering radius \(\rho\) of this lattice. For \(R>\rho\), set
\[
 A_R=\{x\in P_R:\operatorname{Im}\tau_1(x)>0\},
 \qquad B_R=-A_R.
\]
The sets are disjoint, have the same cardinality, and their first complex embedding gives genuine planar point sets. Points on the separating hyperplane are omitted.

Suppose \(w\in O_K\) satisfies
\[
 |\tau_j(w)|\le2(R-\rho)\quad\text{for every }j,\qquad
 \operatorname{Im}\tau_1(w)>2\rho.
\]
Choose \(a\in O_K\) within Euclidean distance \(\rho\) of \(w/2\), and set \(b=a-w\). Every complex-coordinate error is at most \(\rho\), so \(a,b\in P_R\). Their first imaginary coordinates have opposite signs, hence \(a\in A_R\), \(b\in B_R\), and \(w=a-b\). If the first imaginary coordinate of \(w\) is less than \(-2\rho\), apply the same argument to \(-w\), which has the same norm element.

The number of lattice points satisfying
\[
 |\tau_j(w)|\le 2R\quad(1\le j\le d),\qquad
 |\operatorname{Im}\tau_1(w)|\le2\rho
\]
is \(O_K(R^{2d-1})\). To see this without any rationality assumption on the hyperplane, attach bounded fundamental cells to the lattice points. These disjoint cells lie in a fixed-thickness enlargement of the slab and a bounded enlargement of the other coordinate ranges; the resulting volume is \(O_K(R^{2d-1})\). The same estimate shows that omitted hyperplane points are \(o_K(R^{2d})\).

Every norm element in \(\mathcal N_{K/F}(4(R-\rho)^2)\) has an integral representing vector \(w\) in the smaller product disk. If the element is absent from the cross palette, every such representative lies in the slab. Choosing one representative for each absent element injects that exceptional set into the slab lattice points. Thus
\[
 \mathcal N_{K/F}(4(R-\rho)^2)-O_K(R^{2d-1})
 \le |\Delta(A_R,B_R)|
 \le \mathcal N_{K/F}(4R^2).
 \tag{17}
\]
The slab error is negligible against
\(R^{2d}/\sqrt{\log R}\). Formula (1) therefore gives an exact asymptotic:
\[
 |\Delta(A_R,B_R)|
 \sim \mathcal N_{K/F}(4R^2),\qquad
 n_R=|A_R|=|B_R|\sim\frac{c_K}2R^{2d},
\]
and
\[
 \lim_{R\to\infty}
 \frac{|\Delta(A_R,B_R)|\sqrt{\log n_R}}{n_R}
 =2\mathcal E_{K/F}.
 \tag{18}
\]
This is an actual bipartite cross-distance statement for complete half-product disks, not merely a count of an enclosing region.

For \(d=1\), (18) agrees with the elementary upper-half-disk construction for an imaginary quadratic lattice. The proof works in every fixed CM degree and does not require a basis adapted to the separating hyperplane.

## 11. Status and scope

The exact ideal Euler factors, finite quotient, unit cancellation, norm-box realization, shape-character extension, and weighted exceptional-element estimate have been independently reviewed. Formula (1) is recorded as an ordinary proof using the fixed-field Hecke/Frobenian analytic theorem in §4. It is not Lean-verified. The geometric implications (16)–(18) are elementary consequences of (1) and fixed-lattice counting.

All thresholds and errors may depend on \(K/F\). In particular, (18) does not give a uniform estimate when \(K\) and \(R\) vary together. A separate growing-family result is needed to estimate \(\mathcal E_{K/F}\); a separate uniform or direct discrete argument is needed in a genuinely preasymptotic regime.

This note does not count arbitrary ray-class cosets, nonmaximal orders, sparse subsets, or thin windows, and it does not solve the original bipartite distinct-distance problem.
