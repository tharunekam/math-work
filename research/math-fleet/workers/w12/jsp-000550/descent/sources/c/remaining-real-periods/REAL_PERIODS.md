# Real logarithms and the polarization metric for coefficients 4, 6 and 12

For each $r\in\{4,6,12\}$ let $C_r$ be the smooth genus-two curve
\[
 z^2=f_r(t)=9t^6+16rt^5-50rt^3+16rt+9r^2 .
\]
Use the ordered holomorphic differentials $\omega=(dt/z,t\,dt/z)$ and write $O_\pm$ for the infinities where $z/t^3\to\pm3$. Each directory contains enclosures for the real periods and doubled Abelian logarithms on its curve. Every chosen vector has coordinates of absolute value below $3/2$ and squared $2\Theta$-norm below 45. Writing the real periods as the columns of $P$, one has $\|P\|_\infty<2$ and $\|P^{-1}\|_\infty<5$ in maximum-row-sum norm. The $2\Theta$ tangent matrix satisfies $7I<M<110I$. The program checks these strict inequalities over the rationals from the 512-digit intervals.

## Four integral cycles

There are two real roots $p<b<-2$ and two upper roots $u_1,u_2$ in increasing order of real part. The program checks Rouché's inequality on six disjoint disks of radius $1/1000$ centered at the following values and their conjugates.

| $r$ | $p$ | $b$ | $u_1$ | $u_2$ |
|---|---:|---:|---:|---:|
|4|−6.6040|−2.1136|−0.4577+0.6912i|1.2609+0.2792i|
|6|−10.3565|−2.0144|−0.4864+0.8104i|1.3385+0.3745i|
|12|−21.1849|−2.0211|−0.5410+1.0314i|1.4773+0.5452i|

Draw the straight segment from $b$ to each of $\bar u_1,\bar u_2,u_2,u_1$ in that order. For each segment follow one lift out and the other lift back. Choose the outgoing tangent using the branch of the local coordinate $\sqrt{t-b}$ that is positive immediately to the right of $b$. The four tangent arguments are ordered and all lie in $(-\pi/4,\pi/4)$. The four closed lifts intersect only at the shared endpoint $b$. In the square-root coordinate each intersection is transverse, of sign $+1$ in the displayed order. Thus their intersection matrix is the alternating $4\times4$ matrix $\Omega$ with all entries above the diagonal equal to one. Its Pfaffian is $1-1+1=1$. Integral homology of the genus-two curve is unimodular of rank four, so these cycles give an integral basis.

Complex conjugation exchanges the two lifts indexed by $u_j$ and $\bar u_j$, preserving the prescribed outgoing tangent. The fixed sublattice has the two conjugate sums as an integral basis. The full period map on real homology is injective and commutes with conjugation. Consequently $P=2\operatorname{Re}U$ is a primitive real-period basis, where $U$ consists of the two upper periods in order $u_1,u_2$. There is no index factor in the logarithm relation.

Set $V=(\bar U_1,\bar U_2,U_2,U_1)$. The bilinear relations give the Hodge matrix and the tangent matrix of $2\Theta$,
\[
 H_{kl}=\frac i2\int_C\omega_k\wedge\overline{\omega_l}
        =-\frac i2(V\Omega^{-1}\bar V^{\mathsf T})_{kl},
 \qquad M=2H^{-1}.
\]
The identity follows for a symplectic basis by integrating over a fundamental polygon, and change of integral basis gives the displayed factor $-\Omega^{-1}$. The matrix $H$ is real symmetric in these real differential coordinates. In normalized principal coordinates it equals $\operatorname{Im}\tau$. The principal tangent metric is its inverse and tensoring the polarizing bundle with itself doubles the Hermitian form. The runtime checks positivity of the first principal minor and determinant of $H$. [Gaudron, formula (1)](https://www.numdam.org/article/ASENS_2006_4_39_5_699_0.pdf)

## Logarithms and signs

All finite control points below use the positive value of $z$. Their order, followed by the infinity difference $B=[O_--O_+]$, is as follows. Each finite generator represents its point minus $O_+$.

| $r$ | Ordered finite generators $(t,z)$ |
|---|---|
|4|$(-1,15),(1,9),(-2,12),(2,36)$|
|6|$(-1,21),(1,15),(-2,6),(2,42),(-1/2,141/8)$|
|12|$(-1,39),(1,33),(-2,12),(2,60),(-1/2,285/8)$|

Put $a=r^{1/5}$ and $D_a=[(a,5(a^3-r))-O_+]$. Its ordinate is negative. Write $J(t)=\int_t^\infty(1,s)\,ds/\sqrt{f_r(s)}$ and $K=J(b)$, using the positive real square root. The six or seven doubled point logarithms have representatives
\[
 -2J(t_i),\qquad -4K,\qquad 2(J(a)-2K).
\]
Indeed, starting from $O_+$ one moves down to the branch point $b$ on the positive sheet and back along the negative sheet to $O_-$. The resulting log is $-2K$. Ending this second segment at $a$ adds $J(a)$ to that representative. This path also puts every control divisor in the real identity component.

## Two independent integrations

For the 512-digit computation integrate each straight lifted arc directly in Arb. Write $t=b+(u-b)h$, $h=(1+\sin v)/2$, with $v$ from $-\pi/2$ to $\pi/2$. The differential on the outgoing lift equals
\[
 \frac{\sqrt{u-b}}{\sqrt{f'_r(b)}}(1,t)
 \prod_{w\ne b,u}\left(1+\frac{(u-b)h}{b-w}\right)^{-1/2}dv .
\]
Every square root uses the principal branch. Each of the four linear functions starts at one and has nonreal slope, which the program proves for each isolated-root enclosure. This realizes exactly the stated tangent. The inbound lift doubles the integral. The singular endpoint for $K$ is removed by $t=b+(-2-b)s^2$ for $s\in[0,1]$. Positive infinities use the reciprocal coordinate $1/t$. Arb checks holomorphy of all quadrature panels by respecting the integration callback's analyticity flag.

The 18,000- or 23,000-digit computation integrates the two upper lifts on rectangles with rational vertices. A double cover of a disk branched at two points is an annulus, so the lifted boundary is homologous up to orientation to the doubled segment between its branch points. The two rectangles enclose precisely the pairs $\{b,u_1\}$ and $\{b,u_2\}$ and contain their straight segments. The signs are fixed by the independently certified positive first coordinates of both columns. A third rectangle, based at $-2$, encloses $b$ alone. Its lift from the positive sheet ends on the negative sheet. The double cover of its interior is a disk, so this path is homotopic relative endpoints to the real path through $b$. Its integral equals $-2\int_b^{-2}(1,t)\,dt/\sqrt{f_r(t)}$. These orientations and the sheet changes are checked numerically at every analytic panel junction.

The rational fixed-point recurrence and its truncation estimate are supplied in the [shared high-precision integration certificate](../ratio2-real-periods/HIGH_PRECISION.md). The algebraic upper endpoint $a$ is approached from below by dyadic approximants. If the working precision is $L$ bits, the final omitted interval has length less than $2^{-L-2}$. For $1\le t\le2$ all three polynomials satisfy $|f'_r(t)|<25000$ by the triangle inequality. The program verifies $f_r(a)>4$, giving $f_r>1$ throughout this final interval at every requested precision. The recorded additive interval $[-4,4]2^{-L}$ on each doubled component covers its omission. The second high-precision run changes all three contours, the positive-tail cutoff, the real interval subdivisions and the initial dyadic endpoint denominator.

## Files and reproduction

In each JSON file a coordinate interval $[l,h]$ denotes the inclusive endpoints $l/10^d,h/10^d$, with $d$ specified by the file. The period matrix consists of rows for differentials and columns for periods. The doubled point logarithms are listed as rows. The 512-digit files additionally include the inverse period and Hermitian matrices. Exact rational comparisons bind every high-precision interval to the independent 512-digit enclosure.

The following commands use python-flint 0.9.0 with FLINT 3.6.0, GMP and a C++17 compiler. Run them in this directory. Substitute each of the three values of `r`. Use `digits=18000` for 4 and `digits=23000` for 6 or 12.

    sha256sum -c MANIFEST.sha256
    sha256sum -c DEPENDENCIES.sha256
    python3 integrate.py "$r" --digits 512 | cmp - "r$r/periods512.json"
    python3 bounds.py "$r" | cmp - "r$r/bounds.json"
    g++ -O3 -std=c++17 ../ratio2-real-periods/taylor.cpp -lgmpxx -lgmp -o /tmp/real-taylor
    python3 fast_integrate.py "$r" --digits "$digits" --binary /tmp/real-taylor --workers 3 > /tmp/real-primary.json
    cmp /tmp/real-primary.json "r$r/periods$digits.json"
    python3 fast_integrate.py "$r" --digits "$digits" --binary /tmp/real-taylor --workers 3 --cross-check > /tmp/real-cross.json
    cmp /tmp/real-cross.json "r$r/periods$digits.json"
    python3 verify_high.py "$r" | cmp - "r$r/high-verification.json"
