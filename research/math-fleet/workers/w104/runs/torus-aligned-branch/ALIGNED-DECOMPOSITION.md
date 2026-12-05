# Aligned exponents from polynomial decomposition

Retain the notation and hypotheses of the [aligned torus obstruction](ALIGNED-TORUS-OBSTRUCTION.md). In particular $D$ is a fixed odd nongold, non-Kasami ground exponent, $u$ is a fixed odd positive torus residue, $3\le u\le D$, $P=(u-1)/2$, $k=(D-u)/2$, $M=k+P$, and $G(T)=T^kP_u(T)$.

**Every pair with $D\ge 2u+1$ has a six-input derivative fibre at the aligned rotation once $2^m\ge16D^6$.** The conclusion also holds for every $D=2p+1$ with $p$ an odd prime and every $3\le u\le D-4$. Both torus signs are included. With the companion nonaligned theorem, each such fixed pair covers all rotations over sufficiently large fields. The result allows common finite nonzero branch values.

## The unsquared trace input

Use algebraically closed constants $l$ of characteristic two, put $F=l(Y)$, and let $N/F$ be the Galois closure of the ground pair field. It is unramified above zero. The trace cover has fields $E=l(T)$ and $L=l(W)$, where $Y=G(T)$ and $T=W^2+W+\eta$. Here $\eta$ is constant. The tower has degrees $[E:F]=M$ and $[L:E]=2$.

Suppose $I=N\cap E$ is nontrivial. By Lüroth it is rational. There is a unique place above the pole of $Y$ in $E$, hence also in $I$. Choosing a coordinate on $I$ with a simple pole there expresses
$$
G=J\circ V,\qquad j=\deg J=[I:F]>1,\qquad f=\deg V=M/j.
$$
Both maps are polynomials and are separable, since $G$ is separable. As $J$ is unramified above zero, at $T=0$ its ramification index is one and the ramification index of $V$ must be exactly $k$ when $k>0$. In particular $f\ge k$.

If $k>P$, then $M/k<2$. No such $j$ exists, and $E$ is linearly disjoint from $N$. If $M=p$ is prime and $k\ge2$, every nontrivial $j$ would equal $p$, forcing $f=1<k$. Disjointness follows in this case too.

## The only possible extra quadratic field

Once $E$ and $N$ are linearly disjoint, $I'=L\cap N$ has degree at most two over $F$. Indeed $[I':F]=[EI':E]\le [L:E]=2$. If this degree is two, $Y$ must be a separable quadratic polynomial in a coordinate of the rational field $I'$ by the same unique-pole argument. After an affine change of that coordinate this gives an Artin–Schreier equation $Z^2+Z=\lambda Y+\mu$ with $\lambda\ne0$ and $\lambda,\mu\in l$. Its pullback to $E$ is $L$, which already has the equation $W^2+W=T+\eta$. The two Artin–Schreier classes must coincide, so
$$
\lambda G(T)+T+c=V_0(T)^2+V_0(T)
$$
in $l(T)$ for some constant $c$. Every finite pole of the right side would have twice the pole order of $V_0$. Thus $V_0$ is polynomial. If $M>1$ is odd, the identity is impossible by degree. If $M$ is even and $2\deg G'\ge M$, its derivative is impossible: the left side has derivative of degree $\deg G'$ when this degree is positive, whereas $\deg V_0'\le M/2-1$.

For $k=P+1$, $M=2P+1$ is odd. For $k\ge P+2$, write $G'=T^kP'_u$ if $k$ is even and $G'=T^{k-1}(P_u+TP'_u)$ otherwise. Since $P'_u(0)=P_u(0)=1$, $\deg G'\ge k-1\ge M/2$. This excludes $I'$ for the entire range $k>P$, exactly $D\ge2u+1$. The prime-degree family has odd $M>1$ and is covered as well. Consequently $L$ and $N$ are linearly disjoint. The ground-pair curve and the trace curve have a geometrically integral normalized product. The established genus and boundary estimates give $q\ge16D^6$ and the same six distinct physical inputs.

## Finite algebraic tests beyond the two ranges

The proof needs two facts about a given pair. First, no nontrivial polynomial outer factor $J$ of $G$ can be a subfield of $N$. Second, the displayed Artin–Schreier identity must have no solution. These admit the following elementary tests.

* Restrict to indices $j\mid M$, $j>1$ with $f=M/j\ge k$. For even $j$, a separable decomposition requires $\deg G'\le(j-2)f+f-1=M-f-1$. Failure rules out that index.
* For odd $j$, scale the inner polynomial to be monic and translate it so that the coefficient of degree $j-1$ in monic $J$ vanishes. Its unique candidate $V$ is the polynomial part of $G^{1/j}$ at infinity. It is over $\mathbb F_2$ because $j$ is odd and $G$ is binary. Compute $V$ one coefficient at a time by requiring $\deg(G-V^j)<(j-1)f$. Divide in descending powers of $V$ to test $G\in\mathbb F_2[V]$. Any candidate giving a repeated root in the zero fibre of $J$, or a finite branch value of $J$ outside those of $P_D$, is incompatible with $I\subset N$. Thus this rules out indices even for decompositions initially defined over algebraically closed constants.
* To test the Artin–Schreier identity exactly for any $M>1$, choose $h$ with $2^h\ge M$. For each positive odd $a\le M$, let
$$
Q_a(U)=[a=1]+\sum_{2^v a\le M} [T^{2^v a}]G\;\,U^{2^{h-v}}.
$$
The identity has a solution precisely when these binary polynomials have a common nonzero root. To see this, reduce all even powers of $T$ in $\lambda G(T)+T$ modulo $V^2+V$. Its coefficient at $T^a$ is $[a=1]+\sum_v[T^{2^va}]G\,\lambda^{2^{-v}}$. Raising to $2^h$ gives $Q_a(\lambda)$. Constants are Artin–Schreier over $l$. Since $Q_1(0)=1$, the common-root test is a gcd test with no need to remove a zero root.

These tests are sufficient for the six-fibre conclusion whenever every admissible outer degree is ruled out and the quadratic test has no solution. The separate finite-branch criterion can certify further pairs. The accompanying pair census for the original branch criterion has its own scope and counts.
