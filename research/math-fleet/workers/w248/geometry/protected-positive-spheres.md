# Explicitly identifiable long positive geodesics at every congruence level

Let $h_n(r)$ be the original signed sphere size, $\alpha=((3+\sqrt{13})/2)^{1/4}$, and $a=\log\alpha$. For every $0<c<2/a$, there are $b,\eta>0$ such that for every sufficiently large $n$ and every sufficiently large integer $r\le c\log n$, the sphere of radius $r$ in $\mathrm{SL}_2(\mathbb Z/n)$ contains $\gg e^{\eta r}$ explicitly constructible different matrices. For each of these matrices, every integral spelling of length at most $r$ reaching its reduction already reaches that same signed integral matrix. In particular, no new shortest spellings occur upon reduction. Quantitatively the construction gives
\[
 \liminf_{n\to\infty}\frac{\log h_n(\lfloor c\log n\rfloor)}{\log n}
 \ \ge\ (2-o(1))(2-ac)\qquad(c\uparrow 2/a).
\]
The exponent describes an identifiable subpopulation selected before reduction, independently of any expander inequality or enumeration of finite residues.

## A finite positive matrix alphabet of entropy almost twice its logarithmic norm

Let $R=T$ and $L=\left(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\right)$. A list of positive run lengths $k_1,\ldots,k_\ell$, starting with $R$, denotes the positive shear word $R^{k_1}L^{k_2}R^{k_3}\cdots$. These words form a free positive monoid. With $J=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$, this matrix equals $C_{k_1}\cdots C_{k_\ell}J^{\ell\bmod2}$, where $C_k=R^kJ=\left(\begin{smallmatrix}k&1\\1&0\end{smallmatrix}\right)$. The extra $J$ preserves the operator norm. The exact projective distance of the positive shear word is $\sum k_i+2b_L$, where $b_L$ is the number of $L$-runs. In particular, when $\ell$ is even its distance is *exactly* $\sum_i(k_i+1)$. A shortest projective spelling contains a rotation whenever both positive shear types occur: an all-translation spelling represents a power of $T$, whereas these positive words have nonzero lower-left entry. Flipping a rotation between $S$ and $S^{-1}$ proves that each signed lift has the same exact integral distance.

For an integer $H\ge4$, take all primitive pairs $1\le v<u\le H$. There are $\gg H^2$: in the full square, the number of nonprimitive pairs is bounded by $H^2\sum_{j\ge2}j^{-2}\le3H^2/4$ using the integral test, and the two strict triangles divide the primitive off-diagonal pairs equally. Expand $u/v$ as its canonical simple continued fraction with positive quotients and last quotient at least two. Its digit matrix product has first column $(u,v)$ and its second column is coordinatewise no larger, so its operator norm is at most $2H$. Its digit count is at most $2\log_2 H+2$: in two successive digits the denominator of the positive tail column grows by at least a factor of two, as in the exact positive-runs kernel lemma. The named denominator here is the first coordinate when propagating the tail column. The one-step final quotient and the diagonal pair cause no exception to the count.

Restrict to a single digit count $\ell$ by pigeonholing. This gives a concrete computable list $\mathcal A_H$ of $M\gg H^2/\log H$ distinct strings with one fixed number of digits. Its maximum cost $A=\max_{\mathbf k\in\mathcal A_H}\sum(k_i+1)$ is finite. The finite lists are self-delimiting when concatenated in this fixed digit count. Therefore
\[
 \theta_H=\frac{\log M}{\log(2H)}\ \longrightarrow\ 2.
\]
For an explicit choice, retain the smallest digit count attaining the largest class.

## Padding to each prescribed radius

Fix $H$ with $M\ge2$ and $b>0$ satisfying $bA<\log(2H)$. Given the desired large *integer* radius $r$, concatenate
\[
 t=\left\lfloor \frac{br}{\log(2H)}\right\rfloor
\]
arbitrary members of $\mathcal A_H$. Their total cost $s$ is at most $tA\le(1-\delta)r$ for a fixed $\delta>0$. If $t\ell$ is odd, append the single digit $r-s-1$. If $t\ell$ is even, append two digits $r-s-3,1$. For all sufficiently large $r$ these are positive. In both cases there is an even number of resulting digits and the total cost is exactly $r$. Starting with the upper shear $R$ produces distinct integral matrices of exact distance $r$ by the positive normal-form calculation. The first $t\ell$ digits recover their $t$ original letters, so there are exactly $M^t\gg\exp(\theta_H b r)$ outputs even if their padding lengths differ.

Their operator norms satisfy $\|G\|_2\le C(r+1)(2H)^t\le C(r+1)e^{br}$. This follows by multiplying the block norms at most $2H$ and the norm of the long digit matrix, plus the fixed final $C_1$ when applicable. The same bound holds for their inverses and negatives. Only one deliberately long positive run was needed for the cost adjustment.

## Preservation of each individual spelling and the lower exponential rate

Choose also $a+b<2/c$. Suppose an integral word of length at most $r\le c\log n$ projects in the **projective** congruence group to one of the constructed elements $G$. Its integral product $W$ has $\|W\|_2\le\alpha^{r+1}$. Up to an integral sign the product $K=WG^{-1}$ is $I$ modulo $n$, has projective word length at most $2r$ and norm at most $C'(r+1)e^{(a+b)r}=o(n^2)$ uniformly. A nonidentity hyperbolic principal congruence has trace $2\bmod n^2$ after choosing that sign and hence norm at least $(n^2-2)/2$. A nonidentity parabolic principal congruence has projective length at least $n$ by the integral cyclic translation normal form. A nonidentity elliptic principal congruence is impossible for large $n$ by the same trace congruence and the short list of integral elliptic traces. Therefore $K$ is the projective identity. This proves both preservation of the distance and pairwise distinction of all the constructed projective reductions. In the signed group a particular signed lift of $G$ has just its corresponding signed integral spellings, since $G$ and $-G$ have different reductions for $n>2$.

For a fixed $c<2/a$, choose any sufficiently small $b>0$ to meet both strict inequalities above. For the limiting lower rate first fix any $\varepsilon>0$ and then $H$ large enough that $\theta_H>2-\varepsilon$. As $c\uparrow2/a$ choose $b=(1-\varepsilon)(2/c-a)>0$. Eventually $bA<\log(2H)$ holds for this *fixed* $H$, and $a+b<2/c$ holds by construction. With $r=\lfloor c\log n\rfloor$ the resulting exponent in $n$ is at least $(2-\varepsilon)(1-\varepsilon)(2-ac)$. Since $\varepsilon$ is arbitrary this gives the stated lower rate. The coefficient two agrees with the elementary upper exponent for the number of integral determinant-one matrices of bounded height.

[Positive-word signed lengths and congruence trace estimates](https://github.com/tharunekam/math-work/blob/1679efc1d4a81f69aba21f0929d30a56afca46ec/research/math-fleet/workers/w248/structure/congruence-counting/typical-prefixes.md) · [Independent all-level far translation and cumulative tail bound](https://github.com/tharunekam/math-work/blob/96df1c62688f8dc2a1282335403a59d66a4ae07c/research/math-fleet/workers/w248/structure/antipodal-translation-bound.md) · [Verified two-digit denominator growth](https://github.com/tharunekam/math-work/blob/2c40a0d70b2148c61ee42145b214c9f054365891/research/math-fleet/workers/w248/geometry/PositiveRuns.lean)
