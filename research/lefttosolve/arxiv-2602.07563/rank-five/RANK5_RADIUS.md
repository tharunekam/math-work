# The sharp common zero-free numerator disk at rank five

Let \(P_{m,n}(z)\) be the numerator obtained by clearing the finite matching recurrence of rank five, normalized by \(P_{m,n}(0)=Q_{m,n}(0)\), and put \(u=5z/(mn)\). The denominator is
\[
Q_{m,n}(z)=\prod_{a,b\ge0,\ a+b<5}((m-a)(n-b)-(5-a-b)z).
\]
The algebraic continuation in the dimensions permits every real \(m,n\ge5\). The probability model itself uses integer dimensions.

The common open zero-free disk for the numerator has exact radius
\[
r_5=1.04295761286196291053951484171976\ldots .
\]
It is the unique root in \((10429/10000,1043/1000)\) of the following integer polynomial, printed in ascending degree:
\[
\begin{aligned}
p(u)={}&8640000-52632000u+142239450u^2-224885330u^3+230921306u^4\\
 &-161538190u^5+78369800u^6-26192500u^7+5802500u^8-771875u^9+46875u^{10}.
\end{aligned}
\]
Every off-square pair \((m,n)\ne(5,5)\) has a zero-free **closed** disk of radius \(r_5\). The square has precisely one zero on that circle, the simple real zero \(u=r_5\). Its denominator poles occur at \(1,16/15,6/5,8/5,9/5\), so \(r_5\) is also a zero of the square's reduced rational function. This assertion concerns numerator zeros through and beyond the first pole. A direct certificate at \(26/25\) is included independently of the extremal computation. The recovered W08 work already treated integer board dimensions at unit radius. The all-real statement and extremal radius here concern this particular finite-rank refinement.

## From recurrence to an integer certificate

Put \(L_{00}=1\), \(h_i=n-5+i\); take \(1\le i\le5\) in increasing order and \(0\le j\le i\) within each row. At \(j<i\) use
\[
[(m-j)h_i-(i-j)z]L_{ij}
=h_iL_{i-1,j}+\mathbf1_{j>0}(m-j)[(i-j+1)zL_{i,j-1}+h_iL_{i-1,j-1}].
\]
At \(j=i\) use \(h_iL_{ii}=zL_{i,i-1}+h_iL_{i-1,i-1}\). For each node \(v\) in this order let \(D_v\) be the product of diagonals up to and including \(v\). Writing each left diagonal times \(L_v\) as \(\sum_w e_{vw}L_w\), calculate \(N_v=\sum_w e_{vw}(D_{v^-}/D_w)N_w\), with \(D_{00}=N_{00}=1\). Induction gives \(N_v=D_v L_v\). Exact division produces \(P=N_{55}/\prod_i h_i\), verifies \(D_{55}=Q\prod_i h_i\), and verifies the normalization at zero.

The first script expands
\[
V(M,N,u)=\frac{5^{10}}{(mn)^5}P_{m,n}(mn u/5),
\qquad M=m-5,\quad N=n-5 .
\]
The 960 raw terms of \(P\) give 121 coefficient polynomials \([M^aN^b]V\) of \(u\)-degree at most ten, with \(0\le a,b\le10\). The primal normalization factor is positive. The square coefficient is a positive multiple of \(p\) above. For \(r>0\), put
\[
A_r(s;M,N)=(s+1)^{10}V(M,N,r(s-1)/(s+1))
=\sum_{j=0}^{10} a_j(r;M,N)s^{10-j}.
\]
The Cayley inverse \(s=(r+u)/(r-u)\) sends the closed disk minus \(u=r\) into \(\Re s\ge0\); \(a_0=V(M,N,r)\) checks the missing point.

Let \(\Delta_j\) be the \(j\)-th leading Hurwitz determinant formed from \(a_0,\dots,a_{10}\). By the Routh–Hurwitz criterion, \(a_0>0,\Delta_j>0\) for \(1\le j\le10\) place all ten roots in \(\Re s<0\). Each \(\Delta_j\) has separate \(M,N\) degrees at most \(10j\). For \(a_0,\Delta_1,\ldots,\Delta_{10}\) the counts in their full rectangular monomial boxes are respectively
\[
121,\ 121,\ 441,\ 961,\ 1681,\ 2601,\ 3721,\ 5041,\ 6561,\ 8281,\ 10201.
\]
At \(r=26/25\) the program checks **strict positivity of all 39,731 integer-scaled coefficients**. Evaluating the positive polynomials at \(M,N\ge0\) proves closed-disk nonvanishing for every allowed pair.

## Exact computation without coefficient aliasing

At a rational point \(r=A/D\) the script rescales every \(a_j\) by the same positive factor \(D^{10}/g\), with \(g\) the gcd of all integer coefficients after clearing \(D^{10}\). Let \(T_0\ge1\) be the sum of the absolute values of all rescaled coefficients. Every coefficient of each determinant has absolute value at most \(10!T_0^{10}\) by expansion in permutations. Choose \(B=2^w>2\cdot10!T_0^{10}\). Evaluate at \(M=B,N=B^{101}\). Each exponent position \(a+101b\) is distinct because the largest allowed degree is 100. Hence the complete polynomial is recovered from the resulting integer using balanced base-\(B\) digits. The code also checks that every digit outside the relevant degree box vanishes.

For clarity, the fraction-free Routh rows start \(R_0=(a_0,a_2,\ldots)\), \(R_1=(a_1,a_3,\ldots)\). Set \(\Delta_0=\Delta_{-1}=1\) for the recurrence of rows only. At row \(j\ge2\) compute \(R_{j,t}=(R_{j-1,0}R_{j-2,t+1}-R_{j-2,0}R_{j-1,t+1})/\Delta_{j-3}\), padding short rows by zeros. Its first entry equals \(\Delta_j\), by the usual determinantal Routh identity (equivalently by successive condensation of the leading Hurwitz minors). Every scalar division at the encoded integer is checked for exact divisibility. None of the tested divisors vanishes.

## Transport to the algebraic endpoint

Write \(c_{abk}=[M^aN^bu^k]V\) and define
\[
 T=2^{10}\sum_{a,b,k}|c_{abk}|\,2^k,\qquad L=100\cdot10!\,T^{10}.
\]
For \(0\le r\le2\), the sum of the absolute monomial coefficients of each \(a_j\) is at most \(T\) and that of its derivative is at most \(10T\). This follows by expanding \((s-1)^k(s+1)^{10-k}\), whose coefficient absolute sum is bounded by \(2^{10}\). A product of \(j\) entries differentiates into \(j\) terms. The determinant expansion therefore bounds the absolute derivative of each coefficient of every \(\Delta_j\) by \(j!\,j\,10T^j\le L\). The same \(L\) controls the leading coefficient's monomials.

The signs of \(p\) at the stated interval endpoints are opposite. Taylor expansion of \(p'\) around the lower endpoint, replacing every nonconstant term by its absolute upper bound at the interval width, proves \(p'<0\) throughout. Exact rational bisection gives \(l<r_5<h\) with \(L(h-l)\le1/16\). At \(l\) the program checks the minimum canonical coefficient of each \(\Delta_j\), and the minimum among the 120 **nonconstant** coefficients of \(a_0\), against \(L(h-l)\), undoing the content and denominator scaling by \((g/D^{10})^{\max(j,1)}\). All 39,730 comparisons follow from those eleven minima. The square constant of \(a_0\) is a positive multiple of \(p\), which vanishes at \(r_5\). Hence at \(r_5\) the other leading-coefficient monomials and every determinant monomial stay strictly positive. At each off-square point at least one of \(M,N\) is positive and the positive pure degree-one term in that variable gives \(a_0>0\). Routh–Hurwitz proves strict stability there.

At \(M=N=0,\ r=r_5\), \(a_0=0\) and \(a_1=\Delta_1>0\). Expand the order-\(j\) Hurwitz determinant along its first column. This gives \(\Delta_j=a_1\delta_{j-1}\), where \(\delta_q\) denotes the ordinary Hurwitz determinant of the actual degree-nine polynomial with coefficients \(a_1,\ldots,a_{10}\) and \(\delta_0=1\). The nine positive minors \(\delta_1,\dots,\delta_9\) give strict stability of the degree-nine polynomial. The remaining point on the circle is \(u=r_5\), where \(p'(r_5)<0\). This proves both attainment and uniqueness.

## Behavior near the extremal board

The numerical certificate also gives a uniform separation away from the square. Each of the eleven tested canonical minima at \(l\) exceeds one. For \(S=M+N>0\) take \(\epsilon=\min(1,S)/(4L)\). At \(r=r_5+\epsilon<2\), every nonconstant coefficient of \(a_0\) and every coefficient of all Hurwitz minors is at least \(1-1/16-1/4>1/2\). The constant coefficient of \(a_0\) vanishes at \(r_5\) and is therefore at least \(-L\epsilon\) here. Retaining the pure \(M\) and \(N\) terms gives \(a_0\ge S/2-L\epsilon>0\). Thus the closed disk of radius \(r_5+\epsilon\) is zero-free for that board. In particular any sequence of dimensions whose least numerator-root moduli converge to \(r_5\) must converge to the square, even though the parameter domain is unbounded.

The local outward slope is explicit. Since \(\partial_u V(0,0,r_5)<0\), the simple root continues analytically and remains real for nearby real dimensions. All other square roots have strictly larger modulus, and continuity of the roots preserves this gap locally. By symmetry its expansion is \(r_5+c(M+N)+O((M+N)^2)\), with
\[
c=-\frac{[M^1N^0]V(M,N,r_5)}{\partial_u V(0,0,r_5)},\qquad
0.031916859095<c<0.031916859096 .
\]
The slope script verifies the displayed enclosure by rational Taylor bounds on an isolating interval.

## Reproduction

Use Python with SymPy, and a C++17 compiler with GMP. From this directory run:

~~~sh
g++ -O2 -std=c++17 packed_hurwitz.cpp -lgmpxx -lgmp -o packed_hurwitz
python check_rank5_radius.py 26/25 ./packed_hurwitz
python check_rank5_sharp.py ./packed_hurwitz
python check_independently.py ./packed_hurwitz
python check_square_slope.py
python check_phase.py
~~~

The independent check solves the numerical recurrence in exact rationals on a full 11-by-11-by-11 interpolation grid (1,331 identities). It compares every packed minimum and sign count in a mixed-sign test example with a direct Berkowitz determinant computation (173 coefficient positions).

The last command verifies a geometric obstruction to a single dimension-independent half-plane separator for this enlarged disk. At \(u=1+7i/25\), with \(|u|^2=674/625<(26/25)^2\), the three actual numerator vectors on the \(5\times5,\ 6\times6,\ 35\times35\) boards have strictly positive cyclic \(2\times2\) determinants. Thus their triangle contains the origin in its interior. The Routh computation checks each parameter pair's zeros without requiring a shared half-plane for the raw numerator values.
