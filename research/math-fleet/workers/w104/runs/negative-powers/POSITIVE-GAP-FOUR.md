# Positive fractions with gap four

Let $n=2m$, $q=2^m$, let $a>1$ be odd, put $b=a+4$, and suppose $\gcd(ab,q^2-1)=1$. The exponent $d=a/b$ modulo $q^2-1$, its reciprocal, and all their Frobenius rotations have differential uniformity at least six as soon as $q\ge32K^6$, where $K=a(b-1)/2$. The earlier necessary condition $\gcd(n,v_2(b-a))=2$ holds identically for this family. The endpoint $a=1$ gives the reciprocal of the Gold exponent $5$.

## The double zero

Over an algebraic closure of the binary field let $z=X^2+X$, and write $M_j(X)=X^j+(X+1)^j$. For odd $j$, $M_j$ is a monic polynomial in $z$, of degree $(j-1)/2$. Indeed it is invariant under $X\mapsto X+1$ and is monic of degree $j-1$ in $X$. Its roots come from the nontrivial $j$th roots of unity $w=(X+1)/X$. They are simple and collapse in reciprocal pairs on the $z$-line. Consequently $M_a,M_b$ are coprime. The folded derivative rational map

$$F(z)=M_a(X)^b/M_b(X)^a$$

has degree $K$. Its zeros consist of the finite roots of $M_a$, each of multiplicity $b$, and $z=\infty$ with multiplicity $(b-a)/2=2$. Its odd pole orders give separability.

Let $G$ denote the geometric monodromy on the $K$ sheets. Above the geometric zero fibre, inertia acts transitively on the double cluster. Its wild inertia is a 2-group with cyclic odd quotient. It acts trivially on the other clusters because the completed local extensions there have odd ramification index $b$ over algebraically closed residue constants, so their normal closures are tame. The wild group therefore acts nontrivially on the double cluster and trivially everywhere else. Thus $G$ contains a transposition.

## A triple in every arithmetic Frobenius coset

Join two sheets whenever their transposition belongs to $G$. Both $G$ and its arithmetic normalizer preserve this graph. Transitivity makes its connected components equicardinal, of size $s\ge2$. The edge transpositions of a connected graph generate its full symmetric group, supported inside the component. This follows along any path by conjugating one edge transposition by preceding edges. For a given arithmetic Frobenius $\sigma$, choose $g\in G$ taking $\sigma(B)$ back to a chosen component $B$. An element of the symmetric subgroup on $B$ cancels the restriction of $g\sigma$ there. Thus $s\ge3$ gives a fixed ordered triple in this coset.

If $s=2$, take the sheet stabilizer $H$ and its pair-block stabilizer $J$. They satisfy $[J:H]=2$, so $H$ is normal in $J$. In the Galois closure, $J/H$ acts nontrivially on the sheet field $\overline{\mathbb F}_2(z)$, fixing $F$. This produces a deck involution. Any such automorphism of the rational function field is a Möbius transformation, and it fixes the unique double zero $z=\infty$. An affine involution in characteristic two is a translation $z\mapsto z+c$, $c\ne0$. Invariance of the finite zero and pole divisors then forces the monic polynomials $M_a$ and $M_b$ to be invariant under translation. Choose $v^2+v=c$, so $v\notin\mathbb F_2$. Translation by $v$ on $X$ preserves both polynomials. The identity

$$M_{a+4}(X)=X^4M_a(X)+(X+1)^a$$

implies, after translation, subtraction and changing $X+1$ to $X$,

$$(X+v)^a+X^a=v^4\big((X+1)^a+X^a\big).$$

For every positive binary submask $j$ of $a$, the coefficient of $X^{a-j}$ gives $v^j=v^4$. Choose a higher bit $2^i$ of the odd integer $a>1$. Both $2^i$ and $2^i+1$ are submasks. Thus $v^{2^i}=v^{2^i+1}$. Since $v\ne0$ this gives $v=1$, a contradiction. Only $s\ge3$ remains. The same binomial argument rules out a deck involution for every positive power-of-two gap, replacing $4$ by that power, whenever infinity is the distinguished zero.

### The general translation stabilizer

For any positive odd $j$, the identity $M_j(X+v)=M_j(X)$ holds for $v\notin\mathbb F_2$ precisely in the following cases. When $j=1$, the polynomial is constant. When $j=1+2^i$, its translation group consists of the elements of $\mathbb F_{2^i}$. When $j$ has at least three binary digits equal to one, no such $v$ exists.

In fact, for each positive binary submask $e$ of $j$ the coefficient condition for the second difference of $X^j$ is $(v+1)^e+v^e+1=0$. Taking $e=1+2^i$ for each higher bit shows $v^{2^i}=v$. If a third bit $2^k$ occurs, use $e=1+2^i+2^k$. Its condition becomes $(v+1)^3+v^3+1=v^2+v=0$. This contradicts $v\notin\mathbb F_2$. For weight two, the asserted converse follows from $M_{1+2^i}(X)=X^{2^i}+X+1$. Consequently, for arbitrary coprime odd positive $a<b$, a deck involution of the folded map can only occur when both indices have binary weight at most two. The distinguished ramification index $(b-a)/2$ at infinity is positive and strictly smaller than $b$, so every deck involution fixes infinity.

## Six actual inputs

A Frobenius-fixed ordered triple gives a geometrically integral component over $\mathbb F_q$ of the cover of ordered triples of distinct sheets. Its degree is at most $K(K-1)(K-2)$. The two applications of Castelnuovo–Severi in the [triple-curve estimate](ALL-NEGATIVE-EXPONENTS.md) give genus $<2K^3$. Delete branch values, zero, infinity and one. There are at most $2K+1$ by Riemann–Hurwitz, removing fewer than $3K^4$ points upstairs. For $q\ge32K^6$, Hasse–Weil leaves a rational triple. This gives three distinct finite nonzero $z\in\mathbb F_q$ with a common value. For each put $t=1/z$. The two roots of $w^2+tw+1=0$ lie in $\mathbb F_{q^2}$. Then $x=1/(1+w^b)$ parametrizes the pair $x,x+1$. The three pairs are disjoint, and the $b$th powers of the three derivatives equal the common $F(z)$. Invertibility of $b$ makes the derivatives themselves equal. Inversion of an exponent exchanges input and output differences for a permutation, and Frobenius rotation preserves fibre sizes. The field calculation appears in the [positive rational map](POSITIVE-OPPOSITE-PARITY.md).

For inertia, Castelnuovo–Severi, Riemann–Hurwitz and Hasse–Weil see H. Stichtenoth, *Algebraic Function Fields and Codes*, [second edition](https://doi.org/10.1007/978-3-540-76878-4). For the elementary transposition graph argument see J. Hall, [Classical Groups and Geometry](https://users.math.msu.edu/users/halljo/classes/MTH913_S15/cgg_2015-01-08.pdf).

The companion `gap-four-check.py` checks 1,023 binomial identities and coefficient pairs, tests 52 unit exponent/field cases in even degrees 4 through 14, and reconstructs 82 distinct six-input derivative fibres from 4,656 folded input lifts. The finite checks are independent of the threshold proof.
