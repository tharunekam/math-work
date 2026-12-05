# The exact asymptotic onset of horizontal edges

For odd $n\ge3$, let $\ell(n)$ be the minimum odd length of a closed word for the four registered generators of $G_n=\mathrm{SL}_2(\mathbb Z/n\mathbb Z)$. Let $h(n)$ be the smallest radius at which some $g$ and $gT$ have the same distance from the identity. Write $Q_n=G_n/\{I,-I\}$. With $\alpha=((3+\sqrt{13})/2)^{1/4}$, one has

$$
h(n)=\frac{\ell(n)-1}{2},\qquad
\liminf_{\substack{n\to\infty\\n\text{ odd}}}\frac{\ell(n)}{\log n}
=\frac{2}{\log\alpha},\qquad
\liminf_{\substack{n\to\infty\\n\text{ odd}}}\frac{h(n)}{\log n}
=\frac{1}{\log\alpha}.
$$

Both functions are identical for $G_n$ and $Q_n$. The explicit lower bound at each odd level is

$$
\ell(n)\ \ge\ \min\left(n,\frac{2\operatorname{arcosh}(n/\sqrt 2)}{\log\alpha}\right).
$$

Consequently the horizontal term in the translation-edge layer identity vanishes at every radius $d$ whose $2d+1$ is smaller than this bound.

## From odd words to the first horizontal translation edge

The word $T^n$ has odd length and closes in both groups. A shortest odd closed word contains a translation, since every odd power of $S$ survives in either group. Rotating the word cyclically preserves its endpoint. Place a translation in its middle position, using inversion if necessary to obtain a positively directed translation edge. Write the length as $2d+1$. Each side of the middle edge then has a length-$d$ route to the identity. If either endpoint had a shorter route of length $j<d$, joining it to one of the two original routes of lengths $d$ and $d+1$ would give an odd closed walk shorter than $2d+1$. Hence both endpoints have distance $d$. Conversely, geodesics to the endpoints of any horizontal translation edge at radius $d$ give a closed word of length $2d+1$.

To compare the groups, lift a shortest odd projective word to the four integral generator letters. Its value modulo $n$ is either $I$ or $-I$. If a rotation occurs, exchanging that letter with its inverse negates the full product while preserving its length, so a lift closing at $I$ exists. If the word uses only translations, its diagonal entries equal one and the lift already ends at $I$. Quotienting any full-group closed word gives the opposite inequality.

## The trace and the lower bound

Take an odd closing word, using the sign correction just described to arrange that its integral matrix $M$ reduces to $I$ modulo $n$. The action of $S,T$ on the three nonzero binary column vectors is by transpositions. Therefore the image of an odd word at level two is a transposition and has trace zero in $\mathbb F_2$. Writing $M=I+nC$ in the determinant-one equation gives

$$
\operatorname{tr} M=2-n^2\det C .
$$

The trace is even and $n$ is odd, so in fact $\operatorname{tr}M=2+2zn^2$ for some integer $z$. When $z\ne0$, the lift is hyperbolic and has $|\operatorname{tr}M|\ge 2n^2-2$. The logarithm of its spectral radius is then at least $\operatorname{arcosh}(n^2-1)=2\operatorname{arcosh}(n/\sqrt2)$.

A cyclic word representing a hyperbolic matrix has both rotations and translations. The operator norm of a translation run of length $j$ is at most $(j+\sqrt{j^2+4})/2\le\alpha^{j+1}$. The three values $j=1,2,3$ give the bound directly, with equality for $j=3$. For $j\ge3$, the ratio of two successive left sides is at most $(j+1)/j\le4/3<\alpha$. Cyclically rotate the spelling to put a rotation between the last and first translation runs. There is then a distinct rotation available for each run, and every rotation has norm one. The spectral radius, which is invariant under cyclic rotation of the word, is at most $\alpha^{|w|}$.

If $z=0$, the integral lift is parabolic unless it is $I$ itself. The identity has even level-two sign. A primitive integral eigenvector of this parabolic can be completed to a determinant-one integral basis; in that basis $M=T^m$ with $m\ne0$. Since $M-I$ is entrywise divisible by $n$, so is every integral conjugate and hence $n\mid m$. In the projective integral group $C_2*C_3=\langle s,r\rangle$ with $t=sr$, the cyclically reduced syllable length of $t^m$ is $2|m|$. It is a lower bound for the syllable length of any conjugate. Each registered generator contributes at most two syllables, giving $|w|\ge |m|\ge n$. These cases prove the stated finite lower bound.

## Explicit odd moduli reaching the asymptotic constant

Let $B=T^3ST^{-3}S^{-1}=\left(\begin{smallmatrix}10&3\\3&1\end{smallmatrix}\right)$. Its spectral radius is $\alpha^8$ and the displayed spelling has even length eight. For each $m\ge1$ put

$$
A_m=B^m T,\qquad
N_m=1+\sum_{i=1}^{m}\operatorname{tr}(A_m^i).
$$

The matrix $A_m$ has odd level-two sign, so its reduction modulo 2 is a transposition. Its powers reduce to a transposition or the identity; both have trace zero in the binary plane. Thus $N_m$ is odd. For every determinant-one matrix $A$ the Cayley–Hamilton identity gives $A^i+A^{-i}=(\operatorname{tr} A^i)I$. Multiplying the symmetric sum of powers by $A^m(A-I)$ gives the exact factorization

$$
A^{2m+1}-I=
\left(1+\sum_{i=1}^{m}\operatorname{tr}(A^i)\right)A^m(A-I).
$$

The word $(B^mT)^{2m+1}$ consequently closes in the full group at level $N_m$. Its length $(8m+1)(2m+1)$ is odd. The positive matrices $A_m$ and $B^m$ satisfy $A_m\ge B^m$ entrywise, so their Perron eigenvalues satisfy $\rho(A_m)\ge\rho(B)^m=\alpha^{8m}$. Since the other eigenvalue is positive, $N_m\ge\operatorname{tr}(A_m^m)\ge\alpha^{8m^2}$. Therefore

$$
\frac{\ell(N_m)}{\log N_m}\le
\frac{(8m+1)(2m+1)}{8m^2\log\alpha}\ \longrightarrow\ \frac2{\log\alpha}.
$$

The lower bound for all odd levels has this same asymptotic constant. Combining it with the exact relation between horizontal edges and odd words proves both limits.

[Exact norm constant and the central-distance calculation](https://github.com/tharunekam/math-work/tree/cd66962c9be444028751b45477078a45f80a3ec6/research/math-fleet/workers/w248/structure/scalar-extrema) · [Native Lean proof of the odd trace congruence](https://github.com/tharunekam/math-work/blob/91c39a76a4852927c08718b41e13e5e30f8e9ac3/research/math-fleet/workers/w248/odd-girth/OddCongruenceTrace.lean)

The argument determines when an odd-level horizontal term can first occur. The inequalities between successive full spheres around their largest layer remain open.
