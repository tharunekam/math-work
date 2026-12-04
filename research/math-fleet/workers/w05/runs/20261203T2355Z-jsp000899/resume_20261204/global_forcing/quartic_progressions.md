# A quartic geometric progression of squared lengths supports at most seventeen planar sites

Let $S$ be any set of distinct real planar sites whose positive squared lengths lie in $bq^{\mathbb Z}$ with $b>0$ and $q>0$ algebraic of degree four. Then $|S|\le17$. Together with [the degree-at-most-three result](cubic_unit_palettes.md), this proves the target half-distance lower bound for every general-position set with such a progression of ratio degree at most four, using the established unrestricted theorem through seventeen sites. Neither the quartic cardinality bound nor its proof assumes no three collinear.

Replace $q$ by $q^{-1}$ if necessary to have $q>1$. After a similarity the squared-distance matrix $D$ has positive entries $q^{m_{ij}}$ off its zero diagonal, with integral exponents. Its rank is at most four by the two planar coordinate columns and the two additive norm terms. In particular every order-five minor vanishes as an element of $\mathbb Z[q,q^{-1}]$.

## Two specialized matrices

Suppose the primitive minimal polynomial $f$ of $q$ has, in some field, nonzero roots $r$ and $r^{-1}$. Evaluating the source ring at either root takes the off-diagonal entries to the respective powers of $r$ or $r^{-1}$ and preserves the rank upper bound four. Their entrywise product is $J-I$, with $J$ all ones. The entrywise product of matrices of ranks $a,b$ has rank at most $ab$, by expanding their rank-one decompositions. Over every field $J-I$ has rank at least $n-1$, since its kernel consists of constant vectors. Hence $n\le17$. In characteristic zero this gives $n\le16$ when $n\ge2$.

There is also a positive-real variant. If $c,\bar c$ are nonreal complex roots of $f$ with $1<|c|^2<q$, the two specialized matrices have entrywise product equal to the matrix of the positive power $\gamma=\log(|c|^2)/\log q\in(0,1)$ applied to each entry of $D$, with zero diagonal. That matrix is nonsingular, so $n\le16$.

Here is a direct proof of nonsingularity. For $t>0$ the Gaussian matrix $G_{ij}=e^{-tD_{ij}}$ is strictly positive definite on distinct sites. Expanding $e^{2t p_i\cdot p_j}$ in both coordinate monomials after taking out the factors $e^{-t|p_i|^2},e^{-t|p_j|^2}$ expresses its quadratic form as a convergent sum of nonnegative multiples of squares of all polynomial moments of the coefficients with these factors. If all moments vanish, polynomial interpolation on the finite distinct sites makes every coefficient zero. For example a polynomial separating one site from all others is a product of affine linear factors, one vanishing at each other site and nonzero at the selected one. The positive integral representation $s^\gamma=C_\gamma\int_0^\infty(1-e^{-ts})t^{-1-\gamma}\,dt$ follows by substitution for $s>0$ and convergence at both ends. For every nonzero coefficient vector of sum zero the quadratic form of $(D_{ij}^{\gamma})$ is therefore strictly negative, since its integrand is the negative of the Gaussian quadratic form. For the all-ones vector it is strictly positive when $n\ge2$. A real symmetric $n$-by-$n$ matrix with these two properties has $n-1$ negative eigenvalues and one positive eigenvalue.

## Quartic residue tests

Suppose $n\ge18$. Write $f=L W+g$, where its positive leading coefficient $L$ is an integer, $W=(x^2-1)(x^2+x+1)$ is monic, and $g\in\mathbb Z[x]$ has degree at most three. As proved in the [cubic case](cubic_unit_palettes.md), the evaluations $f(1),f(-1)$ are signs and $f(\zeta_3)$ is a unit in the Eisenstein integers. All these evaluations are those of $g$. The same four-coordinate interpolation, this time retaining zero constant and either sign of the leading coefficient of $g$, yields the following twelve remainders. Put $f^*(x)=x^4 f(1/x)$. The second column gives $|\operatorname{Res}_x(f,f^*)|$ for $L\ge1$. The accompanying [symbolic replay](quartic_replay.py) computes each full resultant in $\mathbb Z[L]$ and the exact archimedean endpoint checks.

| $g$ | Absolute reciprocal resultant |
|---|---|
| $-1$ | $(2L^2+4L+1)^2$ |
| $1$ | $(2L^2-4L+1)^2$ |
| $x^3-x-1$ or $-x^3+x+1$ | $(2L^2-1)^2$ |
| $-x^2$ or $x^2$ | $16L^4$ |
| $-x^3$ or $x$ | $L^2(2L-1)^2$ |
| $-x$ or $x^3$ | $L^2(2L+1)^2$ |
| $-x^3-x^2+1$ | $(2L-1)^4$ |
| $x^3+x^2-1$ | $(2L+1)^4$ |

Whenever a prime dividing the resultant does not divide both $L$ and the constant term $e=f(0)$, the two degree-four homogenizations have a common root over the algebraic closure of the prime field and this common root is neither zero nor infinity. Indeed zero and infinity would each require both $L$ and $e$ to vanish. The finite nonzero common root thus triggers the two-matrix argument. In rows with $g(0)=\pm1$, the leading and constant coefficients are coprime. In rows with $g(0)=0$, the factors $2L\pm1$ are coprime to $L$, and in the $\pm x^2$ rows the prime two works for odd $L$.

The cases with resultant absolute value one, or with no good prime in those factors, are immediate from the displayed factorizations. Discard zero constant terms, incompatible with minimality. Outside of $g=\pm x^2$ and even $L$ this leaves the following pairs $(L,g)$:

\[
 (1,x^3-x-1),\quad (2,1),\quad(1,-x^3),\quad(1,x).
\]

## The even leading coefficient

Suppose $g=\varepsilon x^2$, $\varepsilon=\pm1$, and $L$ is even. Work in an algebraic closure of the 2-adic numbers, with a fixed extended valuation normalized at two. Let $h=v_2(L)>0$. A root $x$ of $LW(x)+\varepsilon x^2$ cannot be a unit, since the two summands would then have respectively positive and zero valuation. If $v(x)>0$, then $W(x)$ is a unit, so $v(x)=h/2$. If $v(x)<0$, the monic quartic $W(x)$ has valuation $4v(x)$, so $v(x)=-h/2$. Both signs occur since the constant coefficient is $-L$ and the product of the four roots is $-1$.

Choose a small root $x$, $v(x)>0$, and a large root $y$, $v(y)<0$. Then $xy$ is a unit and its residue is one. In detail, $x^2/L=-\varepsilon W(x)$ and $Ly^2=-\varepsilon y^4/W(y)$ are units; their respective residues are $\varepsilon$ and $-\varepsilon$, using $W(0)=-1$ and monicity of $W$. Their product $(xy)^2$ has residue one in characteristic two, where one is the only square root of one in a field. The matrices specialized at $x,y$ both have rank at most four over the 2-adic algebraic closure. Their entrywise product has rank at most sixteen and all its off-diagonal entries $(xy)^{m_{ij}}$ are units of residue one. Its order-seventeen minors vanish before reduction and hence after reduction. The reduced matrix is $J-I$, giving $n\le17$ as before. Only the product must be integral in this step.

## The two real root tests

The four remaining polynomials (up to positive-leading normalization) occur in reciprocal pairs. Representatives are

\[
 f_1=x^4+2x^3-2x-2,\qquad f_2=x^4-x-1.
\]

For each representative there are just two real roots, one positive $\alpha$ and one negative $-\beta$. The first derivative is $2(x+1)^2(2x-1)$ for $f_1$, and $4x^3-1$ for $f_2$, so there is just one strict extremum in each case. Direct substitution at the rational endpoints gives the open intervals

| Polynomial | $\alpha$ | $\beta$ | $|f(0)|$ |
|---|---|---|---|
| $f_1$ | $(1.10,1.11)$ | $(1.71,1.72)$ | $2$ |
| $f_2$ | $(1.22,1.23)$ | $(0.72,0.73)$ | $1$ |

The reciprocal choices yield exactly the same squared-length progressions for their reciprocally paired positive roots. For the nonreal conjugate pair $c,\bar c$ of each representative, the root product gives $|c|^2=|f(0)|/(\alpha\beta)$. The rational intervals show $\alpha\beta<|f(0)|<\alpha^2\beta$ in each row. The earlier fractional-power result applies, giving $n\le16$. This exhausts all cases and proves the quartic theorem.

The argument places a numerical restriction on a single progression of squared lengths. General real planar configurations may have several independent squared-length ratios or a single generator of larger degree, so the unrestricted target remains open.
