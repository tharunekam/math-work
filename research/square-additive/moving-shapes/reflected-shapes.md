# Reflected grids and centered square progressions

Consider $B=K-A$ up to permutation. Every diagonal sum is $K$, so $K$ is a nonzero square whenever the distinct labels lie in an ordered field and the whole grid consists of squares. Divide by $K$ and translate the labels so the minimum is zero in the rational case. The edge differences $f$ must belong to

$$D=\{f:1+f\text{ and }1-f\text{ are squares}\}.$$

The case $K=0$ cannot contain distinct labels, since a difference and its negative would both be squares. The following arguments use rational labels for the integer-denominator conclusion, and rational functions for the separate degree conclusion.

## Restrictions on five rational labels

The difference set cannot contain both $d$ and $2d$ for $d\ne0$. This would give five rational squares in arithmetic progression, $1-2d,1-d,1,1+d,1+2d$, contradicting Fermat’s four-squares theorem. In particular there is no three-term progression among the labels. [Four squares in arithmetic progression, §13.2](https://dms.umontreal.ca/~andrew/PDF/RationalPtsOnCurves.pdf)

No positive distance can occur three times. Equal distances sharing a vertex would give a three-term progression, while three disjoint pairs need six vertices. Each repeated distance on disjoint pairs gives a four-point parallelogram $\{a,a+u,a+v,a+u+v\}$, and each such parallelogram contributes exactly two repeated distances in the five-label set. There can be at most one parallelogram. Two would share a triple $x,y,z$. The possible fourth vertices are $x+y-z,x+z-y,y+z-x$; any two of them have one of $x,y,z$ as their midpoint. Thus the ten pair distances comprise either ten distinct values or eight distinct values.

Let $H$ be the least common denominator of all the rational square roots of $1\pm f$. Its primes are odd and congruent to one modulo four. Indeed the two roots with sum of squares equal to 2 have the same reduced denominator $q$, and their numerators $u,v$ satisfy $u^2+v^2=2q^2$. Modulo four excludes $2\mid q$; an inert prime dividing $q$ would divide both numerators. The numerators are odd, so $(u\pm v)/(2q)$ have denominators dividing $q$. Writing these two fractions as $X/H,Y/H$, respectively, gives

$$X^2+Y^2=H^2,\qquad H^2|f|=2|XY|.$$

Conversely each representation of $H^2$ as $X^2+Y^2$ gives the desired squares $(X\pm Y)^2/H^2$. Write $H=\prod p^{e_p}$ and choose a Gaussian prime $\pi_p$ above each $p$. Up to Gaussian units, every $X+iY$ is uniquely

$$\prod_p\pi_p^{e_p+k_p}\overline{\pi_p}^{e_p-k_p},\qquad -e_p\le k_p\le e_p.$$

The positive values of $2|XY|$ identify exactly the simultaneous sign change on the nonzero vectors $(k_p)$. Indeed the two values $X^2+Y^2$ and $|XY|$ determine the unordered pair $\{|X|,|Y|\}$. Thus $H$ permits $(\prod(2e_p+1)-1)/2$ positive edge differences. A positive difference has the maximal denominator exponent $2e_p$ at $p$ precisely when $|k_p|=e_p$. In that case $X,Y$ are both units modulo $p$. If $|k_p|<e_p$, both are divisible by $p$. The number of distinct available distances with maximal $p$-denominator is therefore exactly $\prod_{\ell\ne p}(2e_\ell+1)$.

For any $p\mid H$ reduce the five integer labels $H^2a_i$ modulo $p$. They occupy at least two residue classes, since at least one difference has maximal $p$-denominator. Every edge between classes has that maximal denominator. A one-versus-four partition gives four different distances from the singleton, by the three-term progression prohibition. In all other partitions there are at least six cross-class pairs, and the preceding parallelogram bound allows at most two repeated distances. Consequently, for every $p\mid H$,

$$\prod_{\ell\ne p}(2e_\ell+1)\ge4.$$

This rules out all common root denominators supported on a single prime, and all $H=p^a q$ for distinct primes and arbitrary $a\ge1$. The case $H=1$ has no positive available distance.

## Connection with three-by-three magic squares

Given three labels in increasing order with gaps $u,v>0$, the six numbers $1\pm u,1\pm v,1\pm(u+v)$ are squares. The standard magic array

$$
\begin{pmatrix}
1+u & 1-u-v & 1+v\\
1-u+v & 1 & 1+u-v\\
1-v & 1+u+v & 1-u
\end{pmatrix}
$$

has line sum three. All entries are positive, since $u+v<1$ (equality would require 2 to be a rational square). The nine entries are distinct: equality requires $u=v$, $u=2v$ or $v=2u$, each excluded by the doubled-distance condition. A parallelogram in the labels supplies the missing difference $u-v$ as well, giving nine square entries. If the five-label set gives no nine-square magic array, it has ten distinct distances and the ten label triples give ten inequivalent magic arrays with seven or eight square entries. The unique incomplete opposite pair identifies the three complete distances under any dihedral equivalence; these three-distance sets differ from triple to triple. Scaling is fixed by central entry 1. Multiplication by a sufficiently large integer square gives integer arrays. Bremner’s published seven-square example has its two missing cells in different opposite pairs. [Bremner, *On squares of squares II*](https://www.impan.pl/shop/en/publication/transaction/download/product/82367)

## Rational deformations

Let the normalized labels lie in $\mathbb Q(t)$, with degree measured as the degree of their edge differences $f:\mathbb P^1\to\mathbb P^1$. If all differences of a reflected triple have degree at most eleven, they are all constant. In particular any nonconstant reflected grid on at least three labels has some edge of degree at least twelve. The proof also excludes arbitrary edge degrees if the entire triple has its poles in a single complex conjugate pair.

For an edge write $r^2=1+f$, $s^2=1-f$ and put

$$U=(r+is)/(1+i),\qquad U\overline U=1,\qquad f=F(U)=\tfrac i2(U^2-U^{-2}).$$

Here the bar conjugates the coefficients and fixes $t$. For nonconstant $U$, $\deg f=4\deg U$. Each pole of $U$ comes with an equally multiple conjugate zero, and no real point is a pole or zero. Replacing $U$ by $i/U$ preserves $F(U)$; multiplying it by $i$ reverses the sign of $F(U)$.

The three edge differences satisfy $f+g=h$. If one is a nonzero constant $c$ and another varies, then $1-z^2$ and $1-(z+c)^2$ are squares for a nonconstant $z$, since each is a product of two square entries. Their product is a squarefree quartic in $z$ unless $c=0,2,-2$. A nonconstant $z$ would give a nonconstant map from the projective line to the smooth projective genus-one curve of that quartic, contrary to Riemann–Hurwitz. For $|c|=2$ the real bounds $|z|,|z+c|\le1$ force $z$ constant. Distinct labels exclude $c=0$.

Suppose then that the three edges are nonconstant and their parameters have degree at most two. Every conjugate pole pair of one edge must also occur on all three. To see this, suppose it occurs on exactly two. Change edge signs and orient the parameters so the principal parts of $F(U)$ and $F(V)$ cancel at $P$, with $U,V$ both having pole order $m$ there. Then

$$F(U)-F(V)=\tfrac i2(U^2-V^2)(1+U^{-2}V^{-2}).$$

The second factor is a local unit. The ratio $T=U/V$ therefore satisfies $T-\epsilon=0$ to order at least $2m$ for one $\epsilon\in\{1,-1\}$. The same multiplicity and the same sign occur at $\overline P$, because $\bar T=1/T$. If $T$ is nonconstant, $\deg T\ge4m$. On the other hand, cancellation of the common pole and the common conjugate zero gives $\deg T\le\deg U+\deg V-2m\le4-2m$, a contradiction. A constant ratio must equal $\epsilon$, which makes the edge difference zero. A pole on just one of the three edges is already impossible by $f+g=h$.

If all edges have one conjugate pole pair, choose its norm-one linear fractional parameter $Z=(t-P)/(t-\bar P)$. The points $P,\bar P$ are defined over $\mathbb Q(i)$ since the individual zero and pole supports of each oriented parameter are singletons defined over that field. Every parameter is $cZ^n$ with $c\bar c=1$. Orient and sign the parameters so all $n$ are positive and the three edge terms sum to zero. If only two largest exponents coincide, cancellation of the leading coefficients cancels both complete terms, which would leave the third zero. A unique largest exponent also cannot cancel. If all exponents coincide, the three leading coefficients would be unit complex rational Gaussian numbers with sum zero. The ratio of two would give a primitive cube root of unity in $\mathbb Q(i)$, an impossibility. This argument has no bound on $n$.

If there are two conjugate pole pairs, degree at most two forces every parameter to have a simple zero/pole orientation on each pair. There are only two orientation patterns up to simultaneous reversal. Two parameters thus differ by a constant phase after the allowed inversion $U\mapsto i/U$. Absorb any coefficient signs in the parameters and write the third edge as $w=F(U)+F(cU)$ with $c\bar c=1$. Let $b=1+c^2$ and $A^2=b\bar b\in\mathbb Q$. Then

$$A^2-w^2=\left((bU^2+\bar b U^{-2})/2\right)^2.$$

The third edge also gives $1-w^2$ square. For $A^2\ne0,1$ the resulting quartic $(A^2-w^2)(1-w^2)$ is squarefree, again impossible for a nonconstant rational $w$. If $A^2=0$ the edge vanishes. If $A^2=1$ then $c^4+c^2+1=0$, also impossible over $\mathbb Q(i)$. This proves the degree assertion.

## Finite denominator checks

The two independent programs test every normalized reflected triangle whose common root denominator divides one of four stated integers. The largest is $H=1{,}021{,}090{,}952{,}484{,}265$, the product of the first ten primes congruent to 1 modulo 4. Its 29,524 positive distances have no relation $a+b=c$. The Python check enumerates Gaussian representations of $H^2$ and applies a sorted two-pointer test. The C++ check separately enumerates representations of $2H^2$, extracts the centered offsets, and tests unordered sums modulo $2^{61}-1$, with exact integer fallback. The finite conclusions cover all divisors of the individual listed integers; they do not impose a universal numerical height cutoff.
