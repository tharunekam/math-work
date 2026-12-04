# Triangular preimages of a fixed decimal polynomial

Let \(D(m)\) be the nonnegative integer obtained from the ordinary base-ten word for \(m\) by taking absolute differences of consecutive digits, starting from the most significant end. Put \(T_n=n(n+1)/2\).

**Theorem.** Fix \(Q\in\mathbb Z[1/10][X]\) of degree \(d>0\) with positive leading coefficient. If any coefficient of \(Q\) is negative, there are only finitely many pairs \(k,n\ge0\) satisfying
\[
D(T_n)=Q(10^k).
\]
For arbitrary \(Q\) in this class, an infinite solution set forces an identity in \(\mathbb Q[X]\)
\[
P(X)^2=B(X)+8a\,10^bX^{2h},
\qquad \lceil d/2\rceil\le h\le d,\quad a\in\{1,\ldots,9\},\quad b\in\mathbb Z.
\]
Here \(B\) is one of the finitely many explicit inverse branches in section 2. On an infinite subsequence the inputs have length \(2hk+b\). This applies in particular to \(Q=f(f+1)/2\) for each fixed decimal-rational polynomial index \(f\). The sign condition is on the coefficients of \(Q\) itself. For a prescribed \(Q\), section 5 gives an effective decision of infinitude and constructs every infinite family on the resulting finite list. The unrestricted simultaneous-triangular problem remains open in this work.

## 1. Size of the difference

Write the input digits \(d_0,\ldots,d_{L-1}\) from least to most significant, put \(a=d_{L-1}\), and set \(\delta_i=d_i-d_{i+1}\). Multiplication by nine gives
\[
9m=a10^L-d_0+10\sum_{i=0}^{L-2}\delta_i10^i,\qquad
D(m)=\sum_{i=0}^{L-2}|\delta_i|10^i.
\]
For \(m=T_n\), put \(t=3(2n+1)\). Thus \(t^2=9(8m+1)\) and
\[
|t^2-8a10^L|\le 80D(m)+81.
\]
For every \(\varepsilon>0\), all sufficiently large triangular \(m\) satisfy \(D(m)>m^{1/2-\varepsilon}\). It suffices to prove this for \(0<\varepsilon<1/2\). If infinitely many violate it, pass to fixed \(a\) and parity \(L=2s+r\). For \(\alpha=\sqrt{8a10^r}\), dividing the difference of squares by \(10^{2s}(t/10^s+\alpha)\) gives
\[
|t/10^s-\alpha|\ll 10^{-(1+2\varepsilon)s}.
\]
When \(\alpha\) is rational it is integral. The odd \(t\) then differs from the even \(\alpha10^s\) by at least one for \(s\ge1\), a contradiction. Otherwise reduce \(t/10^s\) to \(p/q\). Its denominator is supported on two and five with \(q\le10^s\). The rationals converge to an irrational, so infinitely many are distinct. For large \(s\) they contradict Ridout's restricted-denominator theorem with exponent \(1+\varepsilon\).

The exponent is sharp. For \(X=10^k\) and \(n=2(X-1)/3\), the integer \(T_n=(2X^2-X-1)/9\) has \(k\) twos followed by \(k\) ones, with \(D(T_n)=10^{k-1}\). Thus the lower limit of \(\log D(m)/\log m\) along large triangular integers is \(1/2\). For any prescribed nonconstant \(Q\) above, the bound with \(\varepsilon=1/4\), together with \(D(m)<10^{L-1}\), yields \(ck\le L\le Ck\) for all large solutions, with positive constants depending on \(Q\). A fixed value of \(D\) has only finitely many triangular preimages.

## 2. Exact inverse branches and the first borrow

Write \(10^wQ(X)=\sum_{e=0}^d C_eX^e\) with \(w\ge0\) and integer \(C_e\). If infinitely many \(Q(10^k)\) are integers then \(10^w\mid C_0\). Choose \(H>w\) with \(10^H>2+\max_e|C_e|\) and take \(k>H\). Set
\[
\beta_{-1}=0,\qquad A_e=C_e-\beta_{e-1},\qquad \beta_e=\mathbf 1_{A_e<0}.
\]
For \(e<d\) the base-\(10^k\) chunk is \(A_e+\beta_e10^k\). Its low \(H\) decimal digits spell \(A_e\bmod 10^H\), padded at the left. Its remaining \(k-H\) digits are all zero when \(\beta_e=0\) and all nine when \(\beta_e=1\). The final chunk is \(A_d=C_d-\beta_{d-1}\ge0\). It may vanish, for instance when \(Q=X^d-1\), in which case the preceding band of nines supplies the highest nonzero digit. Shift the full word \(w\) digits right to obtain \(Q(10^k)\). The removed digits are zero. Zero padding above the most significant nonzero digit has signed difference zero.

An inverse uses signed differences \(\delta_i\) with the indicated absolute values and input digits in \(\{0,\ldots,9\}\). Fix the parity of \(k\), the units digit \(d_0\), the leading digit \(a\), the signs of the bounded digit packets and the first sign in each long band of nines. There are finitely many such choices. Across a band of nines the input digits alternate between zero and nine. If the first signed difference at its low end is \(\sigma9\), its contribution to \(\sum_i\delta_i10^i\) is
\[
\frac{\sigma9}{11}10^{-w}
\left(10^H X^e-(-1)^{k-H}X^{e+1}\right),\qquad X=10^k.
\]
The bounded packets contribute monomials with coefficients in \(\mathbb Z[1/10]\). In the constant packet only nonnegative decimal positions contribute, so its bounded-packet coefficient is integral. On each realized branch the telescoping formula becomes
\[
t^2=8aZ+B(X),\quad Z=10^L,\qquad
B(X)=9-8d_0+80\sum_i\delta_i10^i,
\]
where the sum is expressed as a polynomial in \(X\) by the packet formulas. We have \(\deg B\le d\) and \(B(0)\in1+8\mathbb Z_2\). Indeed the constant packet and any lower end of its nine band lie in \(\mathbb Z_2\). In particular \(B(0)\ne0\).

Each coefficient of \(B\) has 11-adic valuation at least \(-1\). If some \(C_e\) is negative, let \(e_0\) be the first borrowed chunk. The coefficient of \(X^{e_0}\) receives the lower end of that nine band and no upper end from an earlier band. Its contribution with a factor of eleven in the denominator is \(\sigma720\,10^{H-w}/11\). Everything else there is integral at eleven, so its valuation is exactly \(-1\).

## 3. Why the unrestricted leading plateau has affine length

Fix one branch. Take \(\rho\in\mathbb Q_2\) with \(\rho^2=B(0)\), which exists since \(B(0)\in1+8\mathbb Z_2\). It is algebraic over \(\mathbb Q\). The quantity
\[
E=(B(X)-B(0)+8aZ)/B(0)
\]
has \(v_2(E)\ge\min(k,L)-O(1)\). At each sufficiently large solution one of the two 2-adic signs gives \(t=\pm\rho(1+E)^{1/2}\). Fix the sign. For each fixed \(N\ge1\), the binomial series truncated just before \(E^N\) gives a polynomial \(W_N(X,Z)\) with algebraic 2-adic coefficients and
\[
|t-W_N(X,Z)|_2\ll_N 2^{-N\min(k,L)}.
\]
Indeed \(v_2({1/2\choose i})\ge-2i\), so the valuations of all terms of the tail are at least \(N(\min(k,L)-O(1)-2)\) for all large \(k\). The constant coefficient of \(W_N\) is nonzero.

Take the primitive integer tuple consisting of \(t\) and all distinct monomials of \(W_N\), including \(1\). Apply the \(p\)-adic Subspace Theorem at \(\infty,2,5\). At infinity and five use the coordinate forms. At two replace the \(t\)-coordinate form by \(t-W_N\), viewed as a linear form in the tuple, keeping the monomial coordinate forms. Each local family is linearly independent. Each monomial is a rational \(\{2,5\}\)-unit whose three absolute values multiply to one. The product of all form values is bounded by
\[
|t|_\infty |t|_5 |t-W_N|_2
\ll_N 10^{C'k}2^{-Nc'k}
\]
for fixed \(c',C'>0\), by section 1. First take \(N\) large enough to make this exponentially decreasing. For that fixed \(N\), the tuple height is at most \(10^{C_Nk}\). The product is less than \(H(\mathbf x)^{-\eta}\) for some fixed \(\eta>0\) at every sufficiently large solution. The theorem places these tuples in finitely many proper rational linear subspaces.

Choose a nonzero rational relation on each subspace. If it has zero \(t\)-coefficient, it gives \(J(X,Z)=0\) for a nonzero rational polynomial, since the monomials were formally distinct. Otherwise it gives \(t=W(X,Z)\) for a rational polynomial. Squaring gives a nonzero polynomial relation
\[
J(X,Z)=W(X,Z)^2-B(X)-8aZ=0.
\]
The right side is not identically zero because \(B(X)+8aZ\) has degree one in \(Z\).

Each such relation confines \((k,L)\) to finitely many affine lines. Select the two largest exponents \(ik+jL\) among terms of \(J\), retaining ties. If \(M\ge2\) is the number of terms, their gap is at most \(\log_{10}((M-1)\max |J_{ij}|/\min |J_{ij}|)\), since the term with largest exponent must be cancelled by the rest. Thus the difference of two distinct integer linear forms belongs to a fixed finite set. A one-term relation has no points. Lines with fixed \(k\) have finitely many triangular inputs by section 1.

## 4. The square on each affine line

On a line containing infinitely many solutions write \(k=vj+r,\ L=uj+s\), with \(u,v>0\) integers, along an unbounded set of integer \(j\). Put \(U=10^j\). We obtain
\[
t^2=F(U)=B(10^rU^v)+8a10^sU^u,\qquad F(0)=B(0).
\]
The earlier Math04 square-at-powers lemma already shows that this is a rational polynomial square, using Siegel’s theorem. [Prior proof](https://github.com/tharunekam/math-work/blob/3b8abd80546beb7ad54eab21bf4d2f08e04cfce5/research/lefttosolve/oeis-a087597/continuations/math04-20261204/pell/sparse-exponents.md).

There is also a direct specialization of the argument above. Repeat the 2-adic expansion in one variable, replacing \(E\) by \((F(U)-F(0))/F(0)\) and using distinct monomials \(U^i\). Now \(v_2(E)\ge j-O(1)\), \(t\ll10^{O(j)}\), and the same height calculation applies. An infinite subspace cannot give a nonzero polynomial relation among the \(U^i\) alone since the \(U\) are distinct. It therefore supplies \(t=P(U)\) on an infinite subsequence for a rational polynomial \(P\), hence \(F=P^2\) identically.

For a branch with a borrow, \(X=10^rU^v\) preserves the coefficient valuation \(-1\) at the first borrowed exponent. The added monomial has coefficient integral at eleven, including any coincidence of exponents. The minimum valuation of the coefficients of \(F\) is exactly \(-1\). For a rational polynomial square this minimum is twice the minimum for its root, since after scaling to valuation zero a nonzero polynomial over \(\mathbb F_{11}\) has nonzero square. The contradiction proves the finiteness assertion for every \(Q\) with a negative coefficient.

For any branch, \(\deg F=u\) because \(9(8m+1)\) lies between positive constants times \(10^L=10^s U^u\) along realized inputs. Also \(u\ge vd\) by the length of \(D(m)=Q(10^k)\). All coefficients of \(F\) below exponent \(u\) occur at multiples of \(v\). Since \(P(0)\ne0\) and \(\deg P=u/2<u\), recursion for the coefficients of \(P^2=F\) gives \(P\in\mathbb Q[U^v]\). Thus \(u=2hv\) for a positive integer \(h\). We obtain \(L=2hk+b\) for an integer \(b\), and replacing \(U^v\) by \(10^{-r}X\) gives the identity stated in the theorem. We have \(2h\ge d\). If \(h>d\), write its root as \(p_hX^h+R(X)\) with \(R(0)\ne0\) and \(\deg R<h\). The highest cross term of \(2p_hX^hR+R^2\) has degree \(h+\deg R>d\), contradicting \(\deg B\le d\) after removing the leading monomial. This proves \(h\le d\).

## 5. An effective decision for infinitude at each fixed polynomial

There is a finite algorithm that decides whether a given \(Q\) as in the theorem has infinitely many triangular preimages as \(k\) varies. It also recovers the infinite families explicitly. Its proof gives no effective bound on the finite exceptional inputs.

If \(Q(0)\notin\mathbb Z\), then \(Q(10^k)\) is nonintegral for all large \(k\), since every positive-degree term becomes integral. If \(Q\) has a negative coefficient, sections 2–4 give finiteness. We may therefore take \(Q(0)\) integral and all coefficients nonnegative. For large \(k\), the finitely many nonzero digit packets of \(10^wQ(10^k)\) are disjoint and the intervening differences are zero. From each possible input units digit, process the nonzero difference digits in order from low to high, taking both signed steps that keep the next digit between zero and nine. Each path is now independent of \(k\). Discard a zero final state; every leading zero difference repeats the terminal digit, and the input must have nonzero leading digit. The remaining branch fixes \(B\) and its final digit \(a\).

For each integer \(h\) in the theorem's range, test whether \(B(0)\) is a nonzero rational square. For its positive square root \(p_0\) successively solve
\[
p_j=\frac{B_j-\sum_{i=1}^{j-1}p_ip_{j-i}}{2p_0},\qquad 1\le j\le h,
\]
where missing coefficients are zero. Discard a zero \(p_h\). Test all remaining square coefficients below \(2h\), then test whether \((p_h^2-B_{2h})/(8a)\) is a positive integral or reciprocal power of ten. If so it determines \(b\) uniquely. The final condition for the word is
\[
2hk+b\ \ge\ \operatorname{length}(Q(10^k))+1.
\]
For positive leading coefficient \(q_d\), write \(10^s\le q_d<10^{s+1}\) with \(s\) integral. Nonnegative lower coefficients give \(\operatorname{length}(Q(10^k))=dk+s+1\) eventually. Thus the length condition is effective: it holds eventually for \(2h>d\), and for \(2h=d\) it is exactly \(b\ge s+2\).

Every branch passing all these tests constructs a genuine triangular input for every sufficiently large \(k\). Perform its signed walk and repeat its final digit \(a\) until the input has length \(2hk+b\). The integer \(m\) constructed in this way has \(D(m)=Q(10^k)\). The telescoping formula and polynomial identity give \(9(8m+1)=P(10^k)^2\). A rational number with integral square is an integer. This integer is divisible by three, and its quotient by three has odd square \(8m+1\), hence is odd. Thus \(m\) is triangular. These \(m\) are distinct for all sufficiently large \(k\), since their lengths increase. Conversely, the finite-branch proof in sections 2–4 forces at least one such compatible branch whenever there are infinitely many solutions. In fact, outside finitely many exceptional inputs all solutions lie on the resulting finite list of polynomial families: any affine line in section 3 carrying infinitely many solutions has the root identity of section 4 and passes the length test.

## References

- D. Ridout, “Rational approximations to algebraic numbers,” *Mathematika* **4** (1957), 125–131. [Publisher](https://doi.org/10.1112/S0025579300001182).
- H. P. Schlickewei, “On linear forms with algebraic coefficients and diophantine equations,” *Journal of Number Theory* **9** (1977), 381–392. [Publisher](https://doi.org/10.1016/0022-314X(77)90073-7).
- J.-H. Evertse, “Diophantine equations and Diophantine approximation,” section on the \(p\)-adic Subspace Theorem. [Author's account](https://pub.math.leidenuniv.nl/~evertsejh/02-stieltjes.pdf). His “The p-adic Subspace Theorem,” Theorem 1.1 with the number of forms equal to the number of variables, gives the precise primitive-integer product inequality used here. [Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf).

## Finite polynomial enumeration and controls

For \(f=aX^u+bX^v+c\) with \(1\le v<u\le9,\ 1\le a,b\le12,\ 0\le c\le11\), the 62,208 choices all have nonnegative coefficients in \(Q=f(f+1)/2\). Each corresponding branch \(B\) has integral coefficients. A rational polynomial root must have a nonzero integral constant \(p_0\), with \(p_0^2=B(0)\). Enumerate the possible input units digit and all feasible signs of the output digits, retaining a nonzero leading digit \(a_0\) and passing branches with a square constant. There are 183,680 such branches, counting each occurrence for its respective index.

At each \(h\) in the theorem's interval, the coefficients \(p_1,\ldots,p_h\) are forced successively by \(2p_0p_j=B_j-\sum_{i=1}^{j-1}p_ip_{j-i}\). Choose \(p_0>0\), since changing the entire polynomial's sign preserves its square. Test the remaining coefficients strictly below degree \(2h\). Finally, the required positive ratio \((p_h^2-B_{2h})/(8a_0)\), with \(B_{2h}=0\) when outside the support, must equal an integral power of ten.

The independent implementation rebuilt each output at a fixed decimal width large enough to separate all coefficients, processed each nonzero digit separately, and used prime 10007 for the initial square test. Four branch/degree pairs met the exact rational square condition below the leading degree. None had the required power-of-ten ratio. The original implementation used direct convolution of the index polynomial and prime 1009 and found the same zero final count. The theorem therefore implies that only finitely many triangular inputs have outputs in the union of these 62,208 prescribed families. The programs do not locate the last exceptional input.

- [Original program](inverse_polynomial.py) and [output](quadratic-9-12.json), run with arguments “quadratic 9 12”.
- [Independent program](audit_inverse.py) and [output](audit-9-12.json), run with arguments “9 12”.
- [Decimal branch controls](check_controls.py) and [output](controls.json). The positive control has \(Q=X/10\) and actual square \((1-4X)^2=1-8X+16X^2\). A borrowed control has \(Q=(X-8)(X-7)/2\), even \(k\ge4\), and the input word formed by concatenating \(4,(09)^{k/2-1},02,7^{k-2},91\). Repeating the leading four leaves \(B(X)=961-(5000X+280X^2)/11\) unchanged. In this example both the constant square test and the inverse digit tests pass, and the first-borrow valuation is \(-1\).

For the linear index \(f=aX+c\), write \(B_1=8u_1,\ B_2=8u_2\), where \(u_1,u_2\) are signed digit sums on the integer packets \(5a(2c+1)\) and \(5a^2\). Assume \(a>0,\ c\ge0\). The first packet is nonzero and its signed sum is nonzero because its most significant nonzero digit exceeds the largest possible absolute value of the entire lower tail in positional value. Hence \(p_1\ne0\). The degree option \(h=2\) would require \(2p_1p_2=0\) at degree three with \(p_2\ne0\), so only \(h=1\) remains. With \(p_0^2=B_0\) this is exactly the necessary condition
\[
\frac{2u_1^2-B_0u_2}{B_0a_0}\in 10^\mathbb Z
\]
where \(a_0\) is the terminal input digit in the low-to-high walk.

The [specialized enumerator](linear_indices.cpp) checked all \(1\le a\le10^6,\ 0\le c\le10^6\). The 1,000,001,000,000 parameter choices reduce to 54 feasible low states as \(c\) varies and 137,110,211 complete sign paths after the two further packets. None meets the displayed condition. The products and squares in that condition use signed 128-bit integer arithmetic. For the stated bounds both \(|u_1|\) and \(|u_2|\) are at most \(5\cdot10^6(2\cdot10^6+1)\), and \(B_0\le9+80T_{10^6}\); these bounds are within the arithmetic capacity. The [full result](linear-1m.json) and [smaller run](linear-100k.json) give exact bounds. At \(1\le a\le100,\ 0\le c\le100\), the general rational-polynomial search and the specialized program both give 10,100 indices, 3,048 complete sign paths, and zero candidates.

The separate [quadratic-index search](search_quadratic.py) with \(f=aX^2+bX+c,\ 1\le a,b\le70,\ 0\le c\le100000\) covers 490,004,900 parameter choices. Enumerating the low packet alone leaves 41 possible constants \(c\). Across the 200,900 remaining indices there are 1,179,523 complete sign paths with nonzero leading digit and square constant. The exact square and decimal-top search found no candidate. [Result](quadratic-70-100k.json).
