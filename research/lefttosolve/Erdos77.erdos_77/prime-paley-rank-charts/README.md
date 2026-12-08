# A sharp threshold for the local rank-fitting scheme of prime Paley graphs

Let $p\equiv1\pmod4$ be prime, $a=(p-1)/2$, and let $A$ be the ordinary adjacency matrix of the Paley graph on $\mathbb F_p$. Work over any characteristic-$p$ field $K$. Start from the spectral diagonal $1/2$ and change precisely $s$ entries, whose support is $S$, where $0\le s<a$. The resulting residue matrix has rank $r=a+1+s$. Consider the scheme cut out by all $(r+1)$-minors of $A+\operatorname{diag}(d)$ near this point. The $s$ unit exception values are free parameters.

**Theorem.** In its $p-s$ outside diagonal coordinates the local ideal is the sum of $p-2-2s$ independent linear equations and the full square of the remaining $s+2$ normal coordinates **if and only if**
$$p\ge4s+9.$$
In this range the special-fibre transverse algebra has length $s+3$, with a square-zero maximal ideal of dimension $s+2$. Integrally over $\mathbb Z_{(p)}$ the local algebra consists of the horizontal spectral double cover $z^2=p/4$ and a square-zero module of rank $s+1$ over its ramification locus, killed by $p$ and $z$. In particular the theorem applies to infinitely many actual Paley graphs and to arbitrarily many changed sites.

The independent displacement proof identifies every rank-at-most-$r$ diagonal globally in the sharp range: it differs from the scalar $1/2$ at at most $s$ sites. It also proves an unbounded real–rational fitting-rank gap for the same graphs. [Global support and field separation](field-separation.md) The modular Paley rank is classical. Brouwer and van Eijl discuss the polynomial-rank method and the ranks of the Paley family. The first-order census below uses the classical finite-field Hankel rank count. [Brouwer–van Eijl, 1992](https://doi.org/10.1023/A:1022438616684) · [Dwivedi–Grinberg, 2022](https://arxiv.org/abs/2109.05415)

## The residue rank and the linear equations

In characteristic $p$ the entries of the scalar matrix $B=A+\frac12 I$ are $(1+(i-j)^a)/2$. In the Vandermonde basis $1,X,\ldots,X^a$, the coefficient matrix is an invertible antidiagonal matrix with one addition at $(0,0)$. All binomial coefficients in row $a$ are nonzero modulo $p$. Thus $\operatorname{rank}B=a+1$. Its kernel is the space of evaluation vectors of polynomials of degree at most $a-1$: products with the defining kernel matrix integrate monomials of degree at most $2a-1=p-2$, with zero sum on $\mathbb F_p$.

Let $Q(X)=\prod_{i\in S}(X-i)$. The evaluation functionals at the $s$ exceptional sites are independent on $\ker B$. In a symmetric factorization of $B$ through $a+1$ independent columns, adjoining these $s$ coordinate directions preserves column independence. Therefore adding any nonzero coefficients at these sites gives rank exactly $r$. Its kernel has basis
$$k_b(i)=Q(i)i^b,\qquad 0\le b<n,\qquad n=a-s.$$
The kernel is independent of the values of the exceptional units, which may thus vary in the coefficient ring.

Write $E_{ii}=d_i-1/2$ outside $S$ and $E_{ii}=0$ on $S$. The symmetric Schur complement at a unit $r$-pivot has linear term $(m_{b+c})$, where
$$m_j=\sum_{i\in\mathbb F_p} E_{ii} Q(i)^2 i^j,\qquad 0\le j\le2n-2.$$
The $2n-1=p-2-2s$ moments are independent by Vandermonde evaluation at the $p-s$ outside sites. Choose them as linear coordinates $x$. Their kernel is
$$E_{ii}=P(i)/Q(i)\quad(i\notin S),\qquad P(X)=\sum_{v=0}^{s+1}t_vX^v.$$
Indeed $Q P$ has degree at most $2s+1$, so every required moment is a sum of monomials of degree at most $p-2$. The parameter count gives equality. Extend the $s+2$ coordinates $t_v$ linearly off the kernel in any way.

## The independent quadratic equations

Let $H$ have columns the evaluations of $1,X,\ldots,X^a$ followed by the $s$ exceptional coordinate columns. The base matrix factors as $HCH^T$, with $C$ consisting of the invertible polynomial-coefficient block and the diagonal unit exceptions. Select the symmetric pivot at the sites $I$ consisting of $S$ and any $a+1$ outside sites. Both $H_I$ and the restriction of the kernel basis to the complementary $n$ sites are invertible.

Modulo terms of order three the Schur correction on the kernel is, up to sign, $(E K)_I^TM_{II}^{-1}(EK)_I$. When $x=0$, the column $Ek_b$ is the evaluation of $P(X)X^b$ with its values at $S$ subtracted. Its coefficient vector in $H$ consists of the polynomial coefficients and the $s$ corrections $-P(i)i^b$. The inverse polynomial block has antidiagonal
$$\beta_j=2(-1)^j\binom{a}{j}^{-1},\qquad 0\le j\le a,$$
and at most one additional entry at $(a,a)$. Since $(s+1)+(n-1)=a$, that additional entry gives only the last diagonal location of the kernel array. Every correction from a unit exceptional site depends only on $b+c$. All these terms disappear after taking differences along a kernel anti-diagonal.

Put $h=s+1$. For fixed $0\le k\le2h$, the quadratic monomials $t_vt_{k-v}$ are detected on the anti-diagonal $b+c=a-k$. In the sufficient range $a\ge2h+2$. The permissible ordered values of $b$ run from
$$L=\max(0,h-k)\quad\text{to}\quad U=a-k-L.$$
The coefficients for a pair $v<w$, $v+w=k$, are $\beta_{b+v}+\beta_{b+w}$; for $v=w$ there is just $\beta_{b+v}$. These arrays are symmetric in $b,c$ since $a$ is even and $\beta_j=\beta_{a-j}$. A dependence of their columns modulo the moment direction would therefore give scalars $d_v$, repeated symmetrically as appropriate, such that
$$\sum_{v=v_0}^{v_1}d_v\beta_{b+v}\quad\text{is constant for all }L\le b\le U,$$
where $v_0=\max(0,k-h)$, $v_1=\min(h,k)$ and $D=v_1-v_0=\min(k,2h-k)$.

In $\mathbb F_p$ we have $a=-1/2$. Directly from the binomial recurrence,
$$
\gamma_j=\beta_{j+1}-\beta_j=\frac{\beta_j}{2j+1},\qquad
\frac{\gamma_{j+1}}{\gamma_j}=\frac{j+1}{j+3/2}.
$$
Take successive differences and divide by $\gamma_{b+v_0}$. With $X=b+v_0$ this gives a relation among $(X+1)_i/(X+3/2)_i$, $0\le i\le D$, at all $U-L$ samples, where $(x)_i=x(x+1)\cdots(x+i-1)$. All used $\gamma_j$ have $0\le j<a$, and the intervening denominators are nonzero. The samples are distinct modulo $p$. For $k\le h$ the sample count is $a-2h+k$ with $D=k$; for $k\ge h$ it is $a-k$ with $D=2h-k$. Thus $U-L>D$ in both cases.

After clearing denominators a polynomial of degree at most $D$ vanishes at more than $D$ points. Its terms are
$$F_i(X)=(X+1)_i(X+3/2+i)_{D-i}.$$
They are linearly independent. Evaluate at $X=-1-t$ in order, $0\le t\le D$. Terms with $i>t$ vanish and $F_t(-1-t)=(-t)_t(1/2)_{D-t}\ne0$, since $D\le h<a$. This triangular system forces all $d_v=0$. Consequently the anti-diagonal differences detect every quadratic monomial in all $s+2$ normal parameters.

In the local ring set $J=(x)+(t_0,\ldots,t_h)^2$. All Schur entries lie in $J$ by their linear part. Modulo the maximal ideal times $J$, the independent linear moments and the homogeneous degree-two monomials in $t$ form a basis. The moment terms span the first part and the differences just proved independent span the second part. Nakayama's lemma gives equality with $J$. This applies over the varying exceptional parameter ring as well as after fixing its unit values.

For necessity, the symmetric Schur complement has only $n(n+1)/2$ entries. The proposed ideal has minimal number of generators
$$(2n-1)+(s+2)(s+3)/2.$$
The difference bound is equivalent to $(n-1)(n-2)\ge(s+2)(s+3)$. For $n\ge1$ this requires $a\ge2s+4$, equivalently $p\ge4s+9$. Below the threshold the proposed square-zero local model is impossible.

## Integral local algebra and finite lifts

Work on the same chart with the $s$ unit exception parameters in a local coefficient ring $\mathcal C$ over $\mathbb Z_{(p)}$, and set $z=d_{i_0}-1/2$ at a fixed outside site. There is a spectral quotient $\mathcal A\to\mathcal B$, with $\mathcal B=\mathcal C[z]/(z^2-p/4)$ localized at the residue point. All outside diagonals map to $1/2+z$. This quotient is defined because the characteristic-zero scalar spectral matrix has rank $a+1$ by the usual Paley spectrum and at most $s$ rank-one changes are made, while $\mathcal B$ has no $p$-torsion.

Let $T$ be the kernel. Then $p\mathcal A\cap T=pT$. The just-proved square-zero special fibre implies $z^2=pu$ for a unit $u$: in $\mathcal B$ its image is $1/4$. Also $zT\subseteq pT$. Thus $pT=z^2T\subseteq p^2T$, and Nakayama gives $pT=0$. It follows that $zT=T^2=0$ and the scalar equation $z^2-p/4$ vanishes already in $\mathcal A$, since it belongs to $p\mathcal A\cap T$. This gives a section of the quotient. Reduction modulo $p$ identifies $T$ with the kernel from the special fibre to its scalar double point. The normal space represented by $P/Q$ has dimension $s+2$; after fixing the value at $i_0$ there remain $s+1$ free parameters, with profiles $(i-i_0)i^j/Q(i)$, $0\le j\le s$. Therefore
$$\mathcal A\simeq \mathcal B\ltimes (\mathcal B/(p,z))^{\oplus(s+1)}.$$

Let the test ring be a discrete valuation ring modulo $\pi^\ell$ with residue field size $q$ and $e=v(p)$, allowing $e=\infty$. Above a fixed spectral residue tuple the $s$ unit exceptions contribute $q^{s(\ell-1)}$. For each root $z^2=p/4$, the $s+1$ additional parameters are killed by $p$ and by $z$ and have all pairwise products zero. Thus there are $q^{(s+1)\min(\lfloor\ell/2\rfloor,e,v(z))}$ choices with that root. Equivalently:

| Condition | Number of rank-$r$ fitting lifts per fixed residue |
|---|---:|
| $\ell\le e$ | $q^{s(\ell-1)+(s+2)\lfloor\ell/2\rfloor}$ |
| $\ell>e$ and $e$ is odd, or $\ell>e$ and $p/\pi^e$ has nonsquare residue | $0$ |
| $\ell>e$, $e$ even, and $p/\pi^e$ has square residue | $2q^{s(\ell-1)+(s+2)e/2}$ |

For $\ell>e$ the square root must have valuation $e/2$. In the eligible case the two simple residual square roots of the unit each contribute $q^{e/2}$ choices after rescaling. A unit $r$-pivot makes the determinant and factorization conditions equivalent at these points.

Independently of the sharp threshold, for any $s\le t<a$ the first-order width of a lift over $K[\varepsilon]/\varepsilon^2$ is $a+1+s+\operatorname{rank}(m_{i+j})$. Over a finite residue field, the number of first-order lifts of width at most $a+1+t$ is $q^{2+2t}$ above any fixed $s$-exception tuple. This follows from $q^{2+2s}$ choices in a moment fibre and the classical $q^{2(t-s)}$ count of Hankel arrays of rank at most $t-s$. The condition $t<a$ puts that rank strictly below $n=a-s$.

The native JavaScript verifier constructs every actual anti-diagonal coefficient block for each of the 480 admissible pairs $(p,s)$ with $p<210$, checks its full column rank, verifies the binomial finite differences, and checks all finite sample bounds and nonvanishing denominators. The proof above gives the result for every prime in the stated range. The separate $P(17)$ packet additionally compares 40,800 coefficients with actual graph Schur complements. [Uniform verifier](verify-prime-paley-charts.js) · [Exact census](prime-paley-charts.json) · [Fixed graph computations](https://github.com/tharunekam/math-work/pull/535)
