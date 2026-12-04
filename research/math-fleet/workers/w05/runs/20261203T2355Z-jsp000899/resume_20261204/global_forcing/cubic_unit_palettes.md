# Cubic squared-length progressions and totally positive unit palettes

**Theorems.** Let $S$ be a real planar set of distinct sites.

1. If all its positive squared distances belong to $bq^{\mathbb Z}$ for some $b>0$ and positive real algebraic $q$ of degree at most three, then $|S|\le16$.
2. Suppose after normalizing one edge to squared length one, all squared distances are zero or totally positive algebraic units in a real-embedded cubic field $F$. Then the set either has at most 13 sites or has at least $|S|-1$ distinct positive distances. If $F$ has just one real place the 13-site upper bound holds directly, and total positivity then only asks for positivity at the given embedding.

Thus the original global half-distance assertion holds throughout both families when no three sites are collinear, by the unrestricted small-cardinality bounds. The second family includes unit palettes of rank two in totally real cubic fields. The arguments allow an arbitrary common Euclidean similarity.

## A normalized unit palette gives an exceptional set

Use the complex plane. Send two sites to $0,1$ by a similarity and put $s=|z|^2$ and $t=|z-1|^2$ for every site $z$. Then $z+\bar z=1+s-t$ and $z\bar z=s$. If the normalized squared distances are all algebraic integers, the monic equation $z^2-(1+s-t)z+s=0$ makes every site an algebraic integer. If every positive one is also a unit, each difference $z-w$ of distinct sites is a unit in any conjugation-stable number field containing the sites: its inverse is $(\bar z-\bar w)/|z-w|^2$, an algebraic integer in that field. A set of algebraic integers with all nonzero pair differences units is called an exceptional set, and its largest cardinality is the field's Lenstra constant.

If all normalized squared lengths lie in $F\subset\mathbb R$, every site's real part belongs to $F$. For a nonreal site $z_0$ put $v=\operatorname{Im}z_0\ne0$. Its square is in $F$. By the real dot-product polarization from $|z-z_0|^2, |z|^2,|z_0|^2$, every site's imaginary part times $v$ belongs to $F$. Hence all sites lie in the quadratic extension $L=F(iv)$. If the sites are collinear their normalized real coordinates already lie in $F$ and the set has $n-1$ distinct lengths; one may use $L=F(i)$ when $F$ has one real place and a cardinality bound is desired.

For a totally complex sextic field the Lenstra constant is at most 13. Specifically Leutbecher and Martinet's Theorem 6.1.1 gives at most nine with two possible exceptions. In §§6.1.2–6.1.3 the least nontrivial ideal norms of the exceptions are 13 and 11; every exceptional sequence injects into the corresponding residue ring. Martinet's erratum explicitly confirms that the published error in Proposition 4.1.2 does not affect the results for degree-six fields of unit rank two, which include all totally complex sextic fields. [Leutbecher and Martinet, §§2.1, 6.1.1–6.1.3](https://www.numdam.org/article/AST_1982__94__87_0.pdf) [Martinet, erratum, pp. 1–2](https://jamartin.perso.math.cnrs.fr/AlgNT/LtMerrat.pdf)

## Cubic unit palettes

Suppose first $F$ has only one real embedding. The element $-v^2$ is negative there. Accordingly $L=F(iv)$ has no real embedding, and is a totally complex sextic field. With all normalized positive squared distances units, the exceptional-set result gives $n\le13$.

For a totally real cubic $F$, take three noncollinear pins, the first two $0,1$ and third $z_0=u+iv$. In the frame $(1,z_0)$ their Gram matrix is $G=\left(\begin{smallmatrix}1&u\\u&u^2+v^2\end{smallmatrix}\right)$ with determinant $v^2>0$. All affine site coordinates are in $F$ by polarization, and every squared length is computed by this common $G$. At a real embedding $\sigma$ the transformed sites in this formal frame therefore carry the nondegenerate real form $G^\sigma$. All transformed squared distances of distinct sites are strictly positive by hypothesis.

If $\sigma(v^2)<0$, this form is indefinite and can be taken to the product form $XY$ by a nonsingular real linear change of basis. Write the transformed site coordinates $(X_i,Y_i)$. Since $(X_i-X_j)(Y_i-Y_j)>0$ for each pair, both coordinate orders are strict and agree. At the first site in the common order, both factors measuring separation increase strictly along the remaining sites. Thus $n-1$ transformed squared lengths are distinct. Injectivity of $\sigma$ gives the same count in the original set. Otherwise $\sigma(v^2)>0$ for every real embedding, so $F(iv)$ is again totally complex of degree six, giving $n\le13$. This proves assertion 2.

## A short progression of any algebraic degree up to three

Take $q$ of degree at most three. The ratio of two positive lengths squared is a power of $q$, so normalization to squared edge one preserves the progression $q^{\mathbb Z}$. If $n\ge17$, the [residue-rank argument](modular_palette.md) rules out every homomorphism of $\mathbb Z[q,q^{-1}]$ to a field in which $q^h=1$ for $1\le h\le3$. Otherwise the bound would be at most $(3+1)^2=16$. Let $f\in\mathbb Z[t]$ be the primitive minimal polynomial with positive leading coefficient. This ring is $\mathbb Z[t,t^{-1}]/(f)$ by Gauss's lemma and localization. Thus $f(1),f(-1)\in\{1,-1\}$: a nonunit value would vanish in a prime field (or already in $\mathbb Q$ if zero). Likewise $f(\zeta_3)$ must be a unit of $\mathbb Z[\zeta_3]$, since otherwise a maximal ideal gives a root of order dividing three and nonzero reduction of $\zeta_3$.

Write $f(t)=a t^3+b_1 t^2+c t+e$ with possible leading zeros. Put $A=(f(1)-f(-1))/2$, $B=(f(1)+f(-1))/2$. Write $f(\zeta_3)=r+s\zeta_3$, so $r^2-rs+s^2=1$; the six pairs $(r,s)$ are $(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)$. The coefficients are uniquely given by

\[
 a=(r-B+2A-2s)/3,\qquad b_1=A-a-s,\qquad c=A-a,\qquad e=B-b_1.
\]

Among the $4\cdot6=24$ cases, retaining integral coefficients, positive degree and leading coefficient, and nonzero constant, there remain exactly the following rows. The two columns of signs are $f(1),f(-1)$.

| $f(1)$ | $f(-1)$ | $r$ | $s$ | $f(t)$ |
|---|---|---|---|---|
| $-1$ | $-1$ | $0$ | $-1$ | $t^3-t-1$ |
| $1$ | $-1$ | $-1$ | $-1$ | $t^3+t^2-1$ |

These are reciprocal up to sign. The positive root of each is an algebraic unit since both polynomials are monic with constant $-1$. They have one real root (the discriminant of $t^3-t-1$ is $-23$, and reciprocation preserves the root signatures). Consequently $F=\mathbb Q(q)$ has one real place, and all normalized positive squared distances are units there. The argument above gives $n\le13$, contradicting $n\ge17$. This proves assertion 1, independently of any rational-coordinate or diameter hypothesis.

Palettes over larger fields or with nonunit normalized lengths need not satisfy either theorem. These restrictions do not yield the unrestricted result.
