# The small upper break of the ground polynomial

Let $D$ be an odd non-Gold, non-Kasami integer and use the ground pair field, physical cover, and notation of [Aligned decomposition](ALIGNED-DECOMPOSITION.md). Set $s_0=2^{v_2(D-1)}$, $r=(D-1)/s_0$, $P=(u-1)/2$, $k=(D-u)/2$, $M=(D-1)/2$. Here $r\ge3$. Both torus signs are included.

**All fixed pairs with $2D>3u-1$ satisfy the aligned six-fibre conclusion for every $2^m\ge16D^6$.** This improves the earlier $D\ge2u+1$ range. The criterion below also covers every $D=2p+1$ with $p$ odd prime and every $u\le D-4$. The companion W104 nonaligned theorem then provides all rotations over sufficiently large fields.

## Ground ramification rules out quadratic polynomial factors

The normal closure $N$ of the chosen component $F_D(X)=F_D(X')$ lies inside the splitting field of $F_D(X)-Y$. Indeed its two coordinates are roots of this polynomial. The degree of $F_D$ is $s_0r$. Its derivative equals $F_r^{s_0}$ of degree $s_0(r-1)$. The different exponent at its unique pole is
$$
 2s_0r-2-s_0(r-1)=s_0r+s_0-2.
$$
The faithful transitive upper-group argument from [the aligned branch proof](ALIGNED-TORUS-OBSTRUCTION.md) bounds the largest upper break of this normal closure above infinity by
$$
 B=\frac{2(s_0-1)}{s_0r}<1 .
$$
Every separable quadratic polynomial map has a unique point over infinity with jump one. Consequently no intermediate field of $N$ can give a quadratic polynomial map to the $Y$-line.

Let $E=l(T)$ and $L=l(W)$ with $T=W^2+W+\eta$, $Y=G(T)=T^kP_u(T)$, and algebraically closed constants $l$. Any nontrivial intersection $I=E\cap N$ has a coordinate $V(T)$ with $G=J(V)$ for polynomials $V,J$ by Lüroth and the unique pole. Let $j=\deg J$ and $f=M/j$. Since $N$ is unramified over zero, $J$ is unramified there, and valuation at $T=0$ gives $f\ge k$ for $k>0$. If $k>P/2$ then $M<3k$, forcing $j\le2$. The quadratic possibility was just excluded, so $I=l(Y)$.

This immediately gives $L\cap N=l(Y)$ as well. Since $E$ and $N$ are linearly disjoint, $[L\cap N:l(Y)]\le[L:E]=2$. If nontrivial, this intersection would yield a quadratic polynomial map by the unique pole of $Y$ in $L$, contradicting the ground break bound. With $N$ Galois, disjointness from $L$ implies the geometric integrality required by the rational-point proof. The genus, boundary count and $16D^6$ threshold apply without a condition on $\deg G'$.

## Checking outer indices

For each $j>1$ dividing $M$, set $f=M/j$. In addition to $f\ge k$, an even $j$ requires both
$$
 \deg G'\le M-f-1,\qquad (j-1)B\ge1.
$$
The first follows by differentiation. For the second, the degree-$j$ polynomial $J$ is wildly ramified at its sole pole. Its positive integral Swan conductor on $j$ sheets is at most $(j-1)B$ because its normal closure lies in $N$. In particular every $j=2$ is excluded. If $M$ is odd prime and $k\ge2$, $M$ has no remaining index with $f\ge k$.

There is another exact test for $0<k\le f<2k$, valid even for wild outer degree. Normalize $V(0)=0$ and the leading coefficient of $V$ to one. Since $J$ has a simple zero at zero, $G=bV+O(V^2)$ with $b\ne0$ and $\operatorname{ord}_0 V=k$. Thus $bV$ equals the truncation of $G$ through degree $f$. That truncation must have degree $f$. As $G$ is binary, its leading coefficient is one, so $b=1$ and the candidate $V$ is uniquely determined over $\mathbb F_2$. For $f=1$ one may take $V=T$. For odd $j$, the unique normalized approximate root from [the preceding paper](ALIGNED-DECOMPOSITION.md) works at arbitrary $f$. All these arguments apply to decompositions over $l$.

For any candidate, polynomial division tests $G\in\mathbb F_2[V]$. Its actual outer polynomial must have simple zero fibre and every finite branch value must be a branch value of the ground cover $P_D$. Indices which pass only necessary conditions remain undecided. When every index is ruled out, the preceding field-intersection argument proves the aligned six-fibre theorem.

## Exact census

For the **3,314** fixed pairs with odd nongold, non-Kasami $3\le D\le255$ and odd $3\le u\le\min(D,63)$, the decomposition theorem certifies **3,266**. Every tested pair with $u\le D-4$ passes. The **48** residuals in this range all have $u=D$ or $u=D-2$. The earlier finite-branch criterion certified 2,361 of these same pairs. The other 905 are added by the decomposition test.

The executable JavaScript verifier uses explicit binary polynomial arithmetic. It checks normalized approximate roots against exhaustive monic binary inner-polynomial enumeration in degrees through 20 whenever that branch is invoked. It also asserts the unconditional wedge and prime-degree corollary throughout its scans. The optional column concerning a quadratic on the input side is diagnostic. The ground infinity argument excludes such a polynomial from the ground normal closure even when it exists on the input side.

Run the verifier with Node.js and a destination directory, for example `node decomposition_census.js 255 63 output`. Each row records the unexcluded outer indices, both independent sufficient criteria and their union. The published standalone branch census checks the original 2,361 records with an independent factorization algorithm.
