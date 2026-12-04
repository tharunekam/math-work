# Real periods, Abelian logarithms and the polarization metric for coefficient two

Use $C:z^2=f(t)=9t^6+32t^5-100t^3+32t+36$ and the ordered differentials $(dt/z,t\,dt/z)$. In this basis the chosen real-period matrix has maximum absolute row sum less than 3 and its inverse has maximum absolute row sum less than 1. Each coordinate of each of the four chosen doubled generator logarithms, the doubled pole logarithm, and both primitive real periods has absolute value less than $7/5$. All seven have squared $2\Theta$-norm less than 16. The enclosures at 64 and 512 decimal places store lower and upper integer endpoints with their common denominator specified in the data.

## The primitive real periods

The six roots form three conjugate pairs. The rational complex disks of radius $1/100$ about the upper centers $(-2494+1039i)/1000$, $(-413+502i)/1000$, $(1130+128i)/1000$ and their conjugates are disjoint. For each center $c$, the exact check compares the linear term $f'(c)w$ with the sum of the constant and all higher terms on $|w|=1/100$. The linear term dominates, so Rouché's theorem isolates all six roots. In particular $f$ is positive on the real axis.

Let $Y$ be the inverse image of the closed upper hemisphere under $t:C(\mathbb C)\to\mathbf P^1(\mathbb C)$. It is a double cover of a disk branched at three points. Its boundary is connected and its Euler characteristic is $-1$, so it is a torus with one boundary. The cycles $\gamma_1,\gamma_2$ obtained by traversing the two straight segments between consecutive upper roots on one sheet and back on the other have intersection of absolute value one. Indeed the interiors are disjoint and the lifts cross transversely at the shared simple branch point, as seen in its square-root coordinate. Hence they are an integral homology basis of $Y$. Its conjugate forms the other half of $C(\mathbb C)$, with opposite intersection orientation. The common separating boundary is nullhomologous on each half. Mayer–Vietoris now gives the integral direct sum of their homologies.

Write $U_{ki}=\int_{\gamma_i}\omega_k$, choosing the signs below. Complex conjugation interchanges the cycles with their conjugates. Thus $P=2\operatorname{Re}U$ gives an actual integral basis of the real period lattice, and $iQ=2i\operatorname{Im}U$ gives a basis of the imaginary period lattice. The period map on the full real homology is injective; a real period therefore corresponds to an invariant homology class. Numerically, to six decimals,

$$
P=\begin{pmatrix}0.819289&-1.298918\\-1.191688&-0.717318\end{pmatrix},\qquad
P^{-1}=\begin{pmatrix}0.335887&-0.608223\\-0.558012&-0.383635\end{pmatrix}.
$$

For upper roots $a,b$ joined by an arc write $t=(a+b+(b-a)\sin s)/2$, $s\in[-\pi/2,\pi/2]$. On the chosen sheet the arc differential becomes $(1,t)\,ds/(3i\prod_{r\ne a,b}\sqrt{t-r})$. Each square root uses the principal branch continuously. The other upper root is either strictly to the left or both to the right and below the arc; the lower three have negative imaginary part. The arc never meets a principal branch cut. The branch choice fixes a permissible orientation on each integral cycle. The two period columns have respective first-coordinate signs plus and minus.

## Five chosen real logarithms

Here $G_1,G_2,G_3$ are the indicated positive-sheet points with abscissae $-1,1,2$ minus $O_+$, $G_4=[O_--O_+]$, and $D_a=[P_a-O_+]$ with $a=2^{1/5}$ and $P_a=(a,5(a^3-2))$ on the negative sheet. Put $I(B)=\int_B(1,t)dt/\sqrt{f(t)}$ using a positive real square root. Our five logarithms, all already doubled, are

$$
-2I([-1,\infty)),\quad -2I([1,\infty)),\quad -2I([2,\infty)),\quad
-2I(\mathbb R),\quad -2I((-\infty,a]).
$$

On the upper sheet $t\to+\infty$ gives $O_+$ and $t\to-\infty$ gives $O_-$. On the lower sheet $t\to-\infty$ gives $O_+$. This proves the stated signs and makes the integral representatives unambiguous. In the data, the five logarithms are rows and the two periods are columns.

The [earlier height derivation](../../search2/ratio2-center216/HEIGHT_ENDPOINT.md) gives $\|v\|_\infty<14/x^2$ for the short log. Thus in its period relation, after the certified full Mordell–Weil basis gives $s=1$, one may use $\max|m_j|<28/x^2+(7/5)(1+\sum_i|n_i|)$.

## Polarization normalization

Let $H_{kl}=(i/2)\int_C\omega_k\wedge\overline{\omega_l}$. The bilinear relations on the two halves give the real symmetric matrix
$$H_{kl}=\pm\operatorname{Im}(U_{k1}\overline{U_{l2}}-U_{k2}\overline{U_{l1}}),$$
with its sign fixed by positive definiteness. In normalized principally polarized periods $(I,\tau)$, $H=\operatorname{Im}\tau$ and the principal polarization has Hermitian matrix $(\operatorname{Im}\tau)^{-1}$. Changing the differential basis gives $H^{-1}$ here since $H$ is real symmetric. Doubling the line bundle doubles its Riemann form, giving the tangent matrix $M=2H^{-1}$. This is the convention $(i/2)\sum M_{ij}dz_i\wedge d\overline z_j$ in Gaudron’s norm formula. [Gaudron, 2006, formula (1), page 702](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf)

The computation gives $M_{11}\simeq6.423361$, $M_{12}=M_{21}\simeq0.113050$, $M_{22}\simeq3.862168$. The interval verification gives $3I<M<7I$ by Gershgorin, and separately bounds each of the seven quadratic forms by 16. Therefore the dual norm of any covector is between $1/\sqrt7$ and $1/\sqrt3$ times its Euclidean norm. Orthogonal products of these polarized Jacobians satisfy the same inequalities.

There is a direct size check independent of the period integration. The integral defining $H$ over the unit disk, counted on both sheets, has the weight $2/|f(t)|\ge2/209$. Integrating the squared absolute value of a linear polynomial gives $H\succeq(\pi/209)I$. Each real and imaginary period entry has absolute value less than 512 because the other four roots are at distance exceeding $1/5$ from either segment and $|t|<4$ there. The real and imaginary lattices together have index four in the full lattice. The principal period covolume is $\det H$; accordingly $|\det P\det Q|=4\det H$, also checked by the ball computation. These bounds alone give $\|P^{-1}\|_\infty<10^{12}$.

## Reproduction and data layout

The ball calculation uses python-flint 0.9.0, FLINT 3.6.0. It isolates all roots, passes the required analyticity flag into every square-root evaluation in certified Gauss–Legendre integration, and transforms both unbounded real tails to $[0,1/4]$. The output stores integer pairs as decimal strings. Divide endpoints by the stated denominator power of ten. [python-flint certified integrator](https://python-flint.readthedocs.io/en/latest/acb.html)

    sha256sum -c PERIOD_SHA256SUMS
    python3 integrate.py --digits 64 | cmp - periods64.json
    python3 integrate.py --digits 512 | cmp - periods512.json
    python3 bounds.py | cmp - bounds.json

These enclosures supply analytic inputs for the coefficient-two height calculation. They do not bound the original equal-length problem at other coefficients or lengths.
