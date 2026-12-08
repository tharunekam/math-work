# Exact rank-eleven local equations in characteristic seventeen

At every residue diagonal of rank exactly eleven in characteristic seventeen, the reduced component is a coordinate two-plane. In its fifteen normal coordinates the actual determinantal scheme is the following fixed length-five thickening:
$$
(x_0,\ldots,x_{10})+(t_0,t_1,t_2,t_3)^2 .
$$
The coordinates $x_i$ are the eleven linear moments; the four remaining $t_i$ parametrize the cubic-polynomial directions in the kernel of those moments. Any linear extensions of these four coordinates from that kernel give the same ideal. This gives equations over every characteristic-seventeen field, including at points whose two exceptional diagonal values are not in the prime field.

## An explicit full-rank quadratic obstruction

Retain $S=\{r,s\}$, $Q(X)=(X-r)(X-s)$, and the basis $k_a(i)=Q(i)i^a$ ($0\le a<6$) of the rank-eleven residue kernel from the first-order calculation. Absorb the two unit exception coefficients into the base matrix $M$ so its kernel basis is constant as they vary. Let $E$ be the diagonal matrix of the fifteen outside coordinate differences from nine. It is zero inside $S$. Locally a unit eleven-pivot makes the twelve-minor ideal equal to the ideal of entries of a symmetric six by six Schur complement. Its linear term, in the kernel basis, is $K^TEK=(x_{a+b})$, with $K=(k_a)_a$. In the subspace $x=0$ we have $E_{ii}=P(i)/Q(i)$ outside $S$, where $P(X)=\sum_{p=0}^3 t_pX^p$. [Derivation of these coordinates](ramified-jets.md)

To compute the second-order term, factor the base matrix as $M=HCH^T$. The columns of $H$ are the evaluations of $1,X,\ldots,X^8$ and the two coordinate columns at $S$. The first block of $C$ is the coefficient matrix of $(1+(X-Y)^8)/2$; the remaining two entries are the invertible exception values. Any set $I$ of eleven sites consisting of the two exceptions and nine outside sites gives an invertible square $H_I$, hence a symmetric unit pivot. The seventeen columns formed by the coordinate columns at $I$ and by $K$ also give a change of basis: on the six sites complementary to $I$, the weighted Vandermonde restriction of $K$ is invertible.

In this basis the Schur complement modulo terms of order at least three is
$$K^TEK-(EK)_I^T(M_{II})^{-1}(EK)_I.$$
At $x=0$, the column $Ek_a$ equals the polynomial $P(X)X^a$ evaluated at all sites, corrected by subtracting its two values at the exceptional coordinates. Its coefficient vector in $H$ has those polynomial coefficients followed by $-P(r)r^a$ and $-P(s)s^a$. The second term of the Schur complement is therefore determined by the inverse of $C$. The two exceptional scalar blocks contribute expressions depending on $a+b$ only, hence disappear upon taking differences inside one anti-diagonal of the six by six array.

The inverse of the nine by nine polynomial block has antidiagonal
$$
\beta_j=2(-1)^j\binom{8}{j}^{-1}\pmod {17}
=(2,4,11,3,1,3,11,4,2)_j .
$$
Its only possible extra entry is at $(8,8)$, from the constant term of the polynomial block. On the kernel this contributes only at $(5,5)$, which is a one-entry anti-diagonal and also gives no difference. Consequently, for a fixed coefficient degree $k=p+q$, only entries with $a+b=8-k$ survive in the quadratic obstruction. Up to a common sign, the coefficient of $t_pt_q$ in row $(a,b)$ is
$$\beta_{a+p}+\mathbf1_{p\ne q}\beta_{a+q},\qquad p\le q.$$
Order the pairs $(a,b)$ and $(p,q)$ increasingly by their first entries, with $a\le b$ and $p\le q$. For each $k$, subtract the first row of its anti-diagonal from every subsequent row. The seven resulting matrices are:

| $k$ | Quadratic block over $\mathbb F_{17}$ | Determinant |
|---:|---|---:|
| 0 | $(15)$ | 15 |
| 1 | $(7)$ | 7 |
| 2 | $\left(\begin{smallmatrix}5&9\\16&7\end{smallmatrix}\right)$ | 10 |
| 3 | $\left(\begin{smallmatrix}0&16\\9&6\end{smallmatrix}\right)$ | 9 |
| 4 | $\left(\begin{smallmatrix}5&9\\16&7\end{smallmatrix}\right)$ | 10 |
| 5 | $(7)$ | 7 |
| 6 | $(15)$ | 15 |

Their determinants multiply to eight modulo seventeen. The resulting ten functionals are therefore a basis of the quadratic forms in $t_0,\ldots,t_3$ over every extension field of characteristic seventeen.

## From Taylor coefficients to the scheme ideal

In the local ring let $\mathfrak m$ be its maximal ideal and $L=(x_0,\ldots,x_{10})+(t_0,\ldots,t_3)^2$. The Schur entries belong to $L$ because their common linear part vanishes on $x=0$. In $L/\mathfrak m L$ the eleven $x_j$ and ten monomials $t_pt_q$ for $p\le q$ are a basis, since $x,t$ are linear coordinates in the fifteen independent outside variables. The linear Hankel terms give rank eleven. The ten differences above have vanishing linear terms and span the ten independent quadratic directions modulo $\mathfrak m L$. All higher pure $t$ terms and terms quadratic with a factor of $x$ are in $\mathfrak m L$. Nakayama's lemma gives equality of the Schur ideal with $L$. The unit exceptions remain free. The proof works at nonclosed as well as closed points of the rank-eleven stratum.

In particular, after fixing the two exceptional parameters, the local algebra is $K[t_0,t_1,t_2,t_3]/(t_0,t_1,t_2,t_3)^2$ with vector-space basis $1,t_0,t_1,t_2,t_3$. The full local scheme is a square-zero normal thickening of the reduced two-plane along this stratum. This assertion concerns rank-eleven points; the lower-rank intersections of several coordinate planes have separate local equations.

## Every precision above rank eleven

Over $K[\pi]/(\pi^h)$ lifting a fixed rank-eleven residue point, the moment coordinates must vanish to full precision. In particular the outside differences are uniquely of the form $P(i)/Q(i)$ with $P=\sum_{p=0}^3t_pX^p$ over the quotient. The quadratic equations require all $t_p$ to be divisible by $\pi^{\lceil h/2\rceil}$, and this condition also suffices. Every variable in the maximal ideal can be substituted in the local calculation since the chosen eleven-pivot remains a unit. In this stratum vanishing of all twelve-minors is equivalent to factorization through eleven by the same unit pivot.

For a finite residue field of order $q$, the two unit coordinates have $q^{2(h-1)}$ possible refinements. The four transverse coefficients contribute $q^{4\lfloor h/2\rfloor}$. The total per residue tuple is therefore
$$q^{\,2(h-1)+4\lfloor h/2\rfloor}.$$
In particular at precision two the four normal first derivatives are free; at precision three each of these earlier first derivatives has to be zero. Each first jet with a nonzero normal coordinate already fails at the next precision. At precision $h$ the jets arising from infinite genuine rank-eleven arcs have exactly $P=0$ and number $q^{2(h-1)}$.

The direct verifier checks the full quadratic tensor using actual $11$-pivots of the Paley matrix at all $136$ supports and three independent choices of the unit exception values per support. It compares all $40,800$ entries of the projected Schur tensors with the seven-block formula. It also runs Gaussian elimination directly on $336$ matrices over truncated polynomial rings of precisions one through seven, including fitting jets, violations of the half-precision bound, and violations of the linear moments. [Native verifier](verify-ramified-quadrics.js) · [Exact output](ramified-quadrics.json)
