# Translation thresholds and a congruence injectivity radius

Fix an integer $n>2$. Write $G=\mathrm{SL}_2(\mathbb Z/n)$, $Q=G/\{I,-I\}$, and $t,s$ for the standard generators in the quotient. All lengths use the symmetric word metrics in the registered statement. Let $P_n(X)=\sum g_dX^d$ and $H_n(X)=\sum h_dX^d$ be the sphere polynomials in $G$ and $Q$. The results below concern that exact generating set.

## A formula using two cutoff indices

Put $m=\lfloor n/2\rfloor$ and for $0\le k\le m$ set

$$
 D_k=|{-T^k}|_G-|t^k|_Q .
$$

Inversion gives the same delay at $-k$. By the lift argument in [the structural note](../theory/STRUCTURE.md), positive delay occurs precisely when every quotient geodesic to $t^k$ uses translations alone. In that case $|t^k|_Q=k$. The delay is at most two by appending $S^2=-I$, and $D_0=2$.

If $D_k=0$, there is a geodesic for $t^k$ containing $s$. Append $j-k$ copies of $t$ for any $k\le j\le m$. The result is an $s$-containing spelling of length at most $j$. A shorter spelling for $t^j$ than this one, if it exists, must contain $s$, since all pure-translation spellings have length at least $j$. Consequently $D_j=0$. On the initial interval of positive delays the triangle inequality gives $D_{k+1}\le D_k$, since $|t^k|_Q=k$, $|t^{k+1}|_Q=k+1$ and $|{-T^{k+1}}|_G\le |{-T^k}|_G+1$. Thus

$$
 D_k=\begin{cases}2&0\le k\le A,\\1&A<k\le B,\\0&B<k\le m,\end{cases}
 \qquad 0\le A\le B\le m .
$$

If $n$ is even, parity through reduction modulo two rules out delay one, so $A=B$.

For all odd $n$, and for even $n$ with $B<m$, the identity is

$$
 \boxed{P_n(X)=2H_n(X)-(1+X)^2+2X^{A+2}+2X^{B+1}.}
$$

Indeed, a delayed negative translation at distance $k$ moves from $X^k$ to $X^{k+D_k}$. Count two signs of $k$, then correct the multiplicity at $k=0$. This adds to $2H_n$ the polynomial

$$
 2(X^2-1)\sum_{k=0}^A X^k +2(X-1)\sum_{k=A+1}^{B}X^k -(X^2-1).
$$

The finite geometric sums telescope to the boxed formula. At even $n$ with $B=m$, the antipode has multiplicity one and delay two. Subtract $X^m(X^2-1)$ from the first formula to obtain

$$
 \boxed{P_n(X)=2H_n(X)+(X^m-1)(1+X)^2.}
$$

Thus at every $d\ge3$ the original sphere has at least $2h_d$ elements. In the first formula the excess is supported at two indices, which may coincide. In the second it is supported in the three indices $m,m+1,m+2$. If $J$ is the support of the coefficient correction, the comparison of $g_{d+1}$ with $g_d$ can differ from the doubled quotient comparison only for $d$ in $J$ or $J-1=\{j-1:j\in J\}$. It leaves the shape of $H_n$ undetermined.

## Improved agreement with the integral group

Define

$$
 \alpha=\left(\frac{3+\sqrt{13}}{2}\right)^{1/4}.
$$

If $2d<n$ and $\alpha^d+\alpha^{-d}<n$, reduction modulo $n$ is injective on the integral radius-$d$ ball for the registered metric, both in the special linear group and in the projective quotient. Every finite word lifts, so the spheres through $d$ agree in size with their integral counterparts. In particular those layers increase strictly.

To prove this, let a word of length $L\le2d$ represent a nonidentity integral projective element whose matrix $C$ is congruent to $\epsilon I$ for $\epsilon=\pm1$. Writing $C=\epsilon I+nM$, the equation $\det C=1$ gives $\mathrm{tr}\,C=2\epsilon-\epsilon n^2\det M$. Thus either $|\mathrm{tr}\,C|=2$, or $|\mathrm{tr}\,C|\ge n^2-2$.

In the first case a nontrivial integral parabolic has a primitive integral eigenvector. Extend it to an oriented integral basis to conjugate the projective element to $t^j$ with $j\ne0$. Central congruence is preserved by conjugation, giving $n\mid j$. In the presentation $\mathrm{PSL}_2(\mathbb Z)=C_2*C_3=\langle s,r\mid s^2=r^3=1\rangle$, $t=sr$. The cyclically reduced syllable length of $t^j$ is $2|j|$, a lower bound for the syllable length of any conjugate. Each $s,t,t^{-1}$ contributes at most two syllables. Hence $L\ge |j|\ge n$.

In the second case, cyclically rotate the word before bounding its spectral radius. It must have a rotation and a translation. Arrange to start on a translation run preceded cyclically by a rotation. Each nonempty translation run of absolute net exponent $j$ has Euclidean operator norm

$$
 \lambda(j)=\frac{j+\sqrt{j^2+4}}2\le\alpha^{j+1}.
$$

For $j=1$, $\lambda(1)^2=(3+\sqrt5)/2<\lambda(3)$. For $j=2$, $\lambda(2)^4=17+12\sqrt2<35<18+5\sqrt{13}=\lambda(3)^3$. At $j=3$ equality holds. For subsequent integers $\lambda(j)/j$ decreases and $\lambda(j+1)/\lambda(j)\le(j+1)/j\le4/3<\alpha$. A cancelled run has norm one. Pair each run with its following rotation, which has norm one. The total exponent in the norm bound is at most $L$. The cyclically rotated product is conjugate to $C$, hence the larger eigenvalue modulus $\rho$ is at most $\alpha^L$. Because $\det C=1$ and $C$ is hyperbolic,

$$
 n^2-2\le |\mathrm{tr}\,C|=\rho+\rho^{-1}
 \le\alpha^{2d}+\alpha^{-2d}<n^2-2.
$$

Both cases are impossible. Distinct integral radius-$d$ points colliding after reduction would give such a relation. For the special linear group a projectively trivial relation can only be $I$ or $-I$, and the latter does not reduce to $I$ for $n>2$.

The constant $\alpha$ in the cyclic spectral-radius bound is sharp. The integral word $T^3ST^{-3}S$ has length eight, trace $-11$ and spectral radius $(11+3\sqrt{13})/2=\alpha^8$. This establishes sharpness of the spectral estimate, not of the finite injectivity criterion.

## Remaining question

Neither the positive correction at the cutoff indices nor the injectivity estimate supplies a comparison of consecutive quotient spheres in the central range or throughout the far tail. Watkins and Shearer constructed finite vertex-transitive graphs with nonunimodal distance sequences, so transitivity alone cannot supply that comparison. Their examples do not concern this particular congruence quotient. [Watkins and Shearer, 1987](https://research.ibm.com/publications/counterexamples-to-two-conjectures-about-distance-sequences)
