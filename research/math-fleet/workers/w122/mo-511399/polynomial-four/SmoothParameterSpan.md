# Four positive inputs in the span of the marked points

Write $k$ for the positive integer parameter. In each row consider the original curve $y^2=(1+x)(1+b x)(1+c x)$ with identity at infinity. Let $V_k$ be the rational span of the indicated positive-ordinate points in $E_k(\mathbb Q)\otimes\mathbb Q$. The saturation consists of all rational points whose image lies in $V_k$, including torsion.

| Family | Marks generating $V_k$ | Dimension for large $k$ |
|---|---|---:|
| Sadowski's July 6 family | $k^2+1$, $k^4-2k^3+3k^2-2k$, $k^4+2k^3+3k^2+2k$ | 3 |
| Andrašek's July 9 family | $k^2-1$, $k^4-2k^3-3k^2+6k-1$, $k^4+2k^3-3k^2-6k-1$ | 3 |
| Changing Chebyshev family | $9k^2-6k$, $9k^2+6k$, $36k^2-7$, $(c-1-b)/b$ | 4 |

For the first two rows the fourth positive input is $(c-1-b)/b$. The definitions of $b,c$ and the complete polynomial-coordinate classifications are in [the two published families](AllSections.md) and [the changing family](../b18-unit/ChangingSections.md).

**Theorem.** Fix a finite set $S$ of rational primes. For every sufficiently large $k$ with all prime divisors in $S$, the positive integral abscissas in the saturation of $V_k$ are exactly the four stated marks. The same holds, with a threshold independent of the base, for every sufficiently large $k=g^n$ with integers $g\ge2$ and $n\ge(\log\log k)^3$. On these fibers a fifth positive input forces a rational point independent of all the listed generators. A fiber whose rational rank equals the dimension in the table has exactly four positive inputs on the full curve.

For unrestricted sufficiently large integer $k$ and each fixed $D_0$, the same exclusion holds for points $P$ for which $dP$ belongs to the integral span of the listed marks for some $1\le d\le D_0$. This gives exactly the four marks in that set whenever $D_0$ is large enough to include them. The fixed-$S$ threshold may depend on $S$, the bounded-division threshold may depend on $D_0$, and no numerical parameter threshold is asserted.

## Heights and integer coefficients

Let $H=\max(2,\log k)$. The positive real logarithm of a point at $x>0$, after dividing the ordinate by $\sqrt{bc}$, is
\[
 \ell(x)=\int_x^\infty {dt\over2\sqrt{(t+1)(t+1/b)(t+1/c)}}.
\]
The leading-order calculations below show that the listed generators are independent over $\mathbb Q(k)$. An integral relation would have logarithm equal to an integer multiple of the real period. That multiple is zero near infinity since the individual logarithms approach zero and the period diverges. The distinct orders in the table of series rule out a nonzero vector. The $j$-invariant diverges as the two small branch roots coalesce, so the family is nonisotrivial and the generic canonical height pairing is positive definite. Silverman's specialization theorem applied to the finitely many entries of the Gram matrix bounds its eigenvalues on large fibers between $c_1 H$ and $c_2 H$. [Specialization of canonical heights](https://swc-math.github.io/aws/2024/2024SilvermanNotes.pdf#page=59)

There are constants $C,A$ for which a point $P$ in the saturation with positive integral $x$ satisfies
\[
     dP=\sum_i v_iP_i,\qquad
     1\le d\le CH^A,\qquad \max_i|v_i|\le CH^A.
\]
Here is the height argument, to specify its dependence on the fiber. The integral model $U=bcx,\ V=bcy$ gives a discriminant of logarithmic size $O(H)$. Its minimal discriminant has absolute value between two and a fixed power of $k$. The lower bound uses the theorem that an elliptic curve over $\mathbb Q$ has a bad prime. Thus its Szpiro ratio is $O(H)$ and Petsche's lower bound gives $\widehat h(Q)\gg H^{-8}$ on every nonzero nontorsion point. In the Euclidean canonical height pairing the marked lattice has a fundamental parallelepiped of diameter $O(\sqrt H)$. Each coset in the saturation modulo that lattice and torsion has a representative in it, with pairwise distances $\gg H^{-4}$. Ball packing in dimension three or four bounds their number by a fixed power of $H$. Multiply the index by the uniformly bounded rational torsion order to obtain $d$. [Petsche, Theorem 2](https://nyjm.albany.edu/j/2006/12-16p.pdf) · [Absence of good reduction everywhere](https://warwick.ac.uk/fac/sci/maths/people/staff/visser/effectiveshafarevich.pdf#page=34)

Put $M=\max(1,|v_i|)$. The height pairing gives $\widehat h(P)\gg M^2H/d^2$ for nonzero $v$. The difference between twice the canonical height and the logarithmic abscissa height on an integral short equation is $O(H)$ uniformly in $P$. This follows by telescoping the duplication height inequalities, since its coefficients and nonzero resultant have height $O(H)$. The original $x$ is a positive integer and the integral short abscissa is an affine function of $x$ with integral coefficients of polynomial size in $k$ after the usual fixed integral scaling. Consequently $\log(1+x)\gg M^2H/d^2-O(H)$.

To bound the nonzero real elliptic logarithm $d\ell(P)$ from below, apply David's theorem on the rational short curve to the listed generators and the real period. The change from the normalized real model costs $O(H)$ in logarithmic magnitude. All principal generator logarithms and $\ell(P)$ have size bounded by the real period. The resulting period coefficient has absolute value $O(d+M)$. With $\mathcal E=e$, all $r+1$ height parameters in the cited appendix are $O(H)$ in dimension $r=3,4$. Indeed the curve and generators have heights $O(H)$, and the reduced period ratio has imaginary part $O(1+\log^+|j|)=O(H)$, with rectangular lattice. These parameter choices are detailed in [the corresponding three-generator argument](../signed-cubic-sections/FiveInputsOnSpecializedGroup.md). The resulting logarithmic lower bound costs at most
\[
 C H^{r+1}(H+\log(2+d+M))
                  (H+\log\log(3+d+M))^{r+2}.
\]
Since $\ell(x)\le1/\sqrt{x}$, the height lower bound on $\log(1+x)$ bounds $M^2 H/d^2$ by this expression plus $O(H+\log(2d))$. Because $d$ is polynomial in $H$ and every fixed power of $\log(2+M)$ is $O(M)$, $M$ is polynomial in $H$. The zero vector already satisfies that bound. This argument only uses the indicated subgroup. [David's lower bound in Stroeker–Tzanakis, appendix](https://www.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf#page=16)

## Nonzero periods

Choose the sign of $P$ for its positive principal logarithm. Write $\Omega$ for the real period and $j_0$ for the integer in $d\ell(P)=\sum v_i\ell(P_i)+j_0\Omega$. In the three rows respectively let $(h,B_0)=(2,1),(4,1),(2,12)$, so that $b=B_0 k^h(1+O(k^{-2}))$. Also $b/c=O(k^{-2})$. With complementary modulus squared $(1/b-1/c)/(1-1/c)$, the complete elliptic integral expansion gives
\[
       \Omega=\log(16B_0 k^h)+O(H/k^2).
\]
For $x\ge1$, comparison of its integral with the limiting integrand gives
\[
 \ell(x)=\log\eta_x+O(1/(b x^{3/2})),\qquad
 \eta_x={1+\sqrt{x+1}\over\sqrt x}.
\]
Indeed the two varying factors differ from one by $O(1/(bt))$ for $t\ge x$. Each generator logarithm is $O(1/k)$. [Complete elliptic integral expansion](https://dlmf.nist.gov/19.12#E1)

If $j_0\ne0$, then $d/\sqrt x\ge cH$ for large $k$. This immediately rules out bounded $d$. In the saturation it gives $x\ll d^2/H^2$ and therefore $\log(2+x)=O(\log H)$. The relation yields
\[
 |d\log\eta_x-j_0\log(16B_0 k^h)|\le C H^A/k .
\]
For $S$-smooth $k$, write its logarithm in the fixed prime bases $p\in S$. The additional fixed constant $16B_0$ is rational. All integer coefficients are polynomial in $H$. The degree of $\eta_x$ is at most four and its logarithmic height is $O(\log H)$. Matveev's theorem bounds any nonzero left side below by $\exp(-C_S(\log H)^2)$, contradicting the upper bound for large $k$. For $k=g^n$ use instead the single variable base $g$ of height $H/n$ and exponent $hj_0 n$, still polynomial in $H$. The lower bound is $\exp(-C(\log H)^2\max(1,H/n))$, again contradictory under the stated lower bound on $n$. These estimates follow also from the multiplicative version since exponentiating the small difference changes its size by a factor tending to one. [Matveev's estimate, Theorem 3](https://www.numdam.org/item/10.5802/jtnb.642.pdf#page=17)

It remains to exclude equality. If $x+1$ is nonsquare, $\eta_x^2=(\sqrt{x+1}+1)/(\sqrt{x+1}-1)$ lies in a real quadratic field and has norm one. Its $d$th power cannot be a positive rational other than one, whereas $(16B_0 k^h)^{2j_0}$ is such a rational. If $x+1$ is square, put $F=(1+b(k)x)(1+c(k)x)$. A square input forces $F$ square. In all three families $\deg_k F=2s$ is even with leading term $(Lx)^2 k^{2s}$ for a fixed positive integer $L$. Form the polynomial part $Q_x(k)$ of its positive square root at infinity by matching descending coefficients. They have denominators bounded by a common $O((1+x)^C)$ and numerators of that size, since each matching step only divides by $2Lx$ and the degree is fixed. The polynomial $F-Q_x^2$ has degree at most $s-1$. For fixed positive integral $x$ with $x+1$ square it is nonzero, since otherwise $x$ would give a constant polynomial point on the original curve, contrary to the complete classifications. Its denominator-cleared coefficients are bounded by $O((1+x)^C)$. Beyond $k>C(1+x)^C$ it cannot vanish by the polynomial root bound, $Q_x(k)$ is positive of order $Lx k^s$, and $|\sqrt F-Q_x(k)|$ is strictly between zero and the reciprocal of its common denominator. Thus it cannot give a square. This contradicts $x\le H^A$ for large $k$.

## Zero period

Put $z=1/k$, $w_i=v_i/d$, and $D=\max(2,d,|v_i|)$. The normalized formal logarithm in the chart $q=1/\sqrt{x}$ is
\[
            I(q,z)=\int_0^q{dt\over\sqrt{(1+t^2)(1+t^2/b)(1+t^2/c)}} .
\]
It and its local inverse in $q$ are analytic on fixed complex neighborhoods of zero, with rational Taylor coefficients. The generator logarithms are analytic there with rational coefficients. The following independent linear combinations, in the order of the generator table, have the displayed first terms. The three and four integral row vectors are nonsingular over $\mathbb Q$.

| Family | Combination vectors | First terms |
|---|---|---|
| Each published family | $(1,0,0),(0,1,0),(0,1,-1)$ | $z,z^2,2z^3$ |
| Changing family | $(1,0,0,0),(1,-1,0,0),(1,1,-4,0),(0,0,0,1)$ | $z/3,2z^2/9,z^3/27,z^5/324$ |

With $j_0=0$, a zero $v$ would give $\ell(P)=0$, impossible at finite positive $x$. For nonzero $w$, divide the combination $\sum w_i\ell(P_i)$ by its first power $z^a$, according to which successive rational leading terms cancel. On each of these finitely many linear strata the new leading term is a nonzero rational linear form $L(w)$ with fixed coefficients. In particular $|L(w)|\ge c/d$. The later coefficients have sizes at most $C D R^{-j}$ by the fixed radii of analyticity. On $|z|\le c_0/D^2$ the sum after that leading term has size less than $|L|/2$. Inverting $I$ there gives an abscissa germ $X_w$ with pole order $2a$ and uniformly $|z^{2a}X_w|\le C D^2$.

Work in the Noetherian algebra obtained from $\mathbb Q[w_1,\ldots,w_r]$ by imposing the linear vanishing conditions and adjoining $1/L$. Formal reversion shows every Laurent coefficient of $X_w$ belongs to that algebra. Let $P_w(k)$ be its polynomial part, including the constant term. When evaluating at a rational word of the given size, the common denominator of its coefficients is bounded by $C D^C$. The ideal generated by all positive-power tail coefficients has a finite generating initial segment, say through order $J$, independent of the word on this stratum. If the tail is nonzero, its first nonzero coefficient occurs by $J$ and has absolute value at least $c D^{-C}$ by its fixed rational expression. Cauchy's estimates on the disk above bound each coefficient of index $j$ by $C D^2(CD^2)^{j+2a}$. Consequently for $k>C D^C$ its first surviving tail term dominates all later ones, and the absolute size of the entire tail is less than the reciprocal of the denominator of $P_w(k)$. At these integral $k$ the nonzero tail excludes an integral $X_w$. Since $D$ is polynomial in $\log k$, this applies uniformly on sufficiently large fibers.

If the entire tail vanishes, $X_w$ is a polynomial with rational coefficients. On the original, unscaled curve the corresponding formal point satisfies $dQ=\sum v_iP_i$ identically near infinity by the group logarithm, hence algebraically. Its ordinate belongs to at most a quadratic extension of $\mathbb Q(k)$ because $X_w$ belongs to $\mathbb Q[k]$. If conjugation negated that ordinate, it would force $2\sum v_iP_i=0$, contradicting the established generic independence. Thus this is an actual polynomial abscissa of a rational point over $\mathbb Q(k)$. The two available complete polynomial-coordinate classifications leave exactly the four positive choices in each row for large $k$.

Finally all four belong to the stated span. This is immediate in the changing family. For the published families denote the three marked points by $A,B,C$ in the order above and let $P_0=(0,1)$ and $T_c=(-1/c,0)$. The regular mark belongs to $P_0+T_c$. Chord addition gives $C-B=2P_0$ for Sadowski and $P_0+A+B-C=T_c$ for Andrašek. Run the checker for these identities, the leading logarithm fractions and the square-gap leading coefficient.
 
    node smooth-span-check.mjs
