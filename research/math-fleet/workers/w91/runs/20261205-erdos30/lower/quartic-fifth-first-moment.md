# Why the first two moments leave the fifth-site case open

Let $E=\mathbf F_{q^2}$, let $x$ generate its multiplicative group, and write $\bar z=z^q$. Put $L=2(q-1)$ and define
$$
 P(s)=\prod_{i=0}^{L-1}\bigl(1-\operatorname{Tr}(s x^i)\bigr).
$$
A nonzero value of $P(s)$ marks an empty length-$L$ window for the trace-one ruler.

Consider a generator satisfying the four-site quartic construction. Suppose the maximum empty length is at most $L+4$. The three intermediate maximal lengths excluded by the secant argument leave at most one gap of empty length $L$ and at most one of length $L+4$. Repeated directed gaps of either length would violate the Sidon property. All nonzero contributions from $E^\times$ would therefore come from a single starting position and a block of five consecutive starting positions, with either block possibly absent.

For a boundary distance $D\in\{L+1,L+5\}$, set $d=x^D$. For $q\ge5$ these distances are nonzero modulo $q+1$, so $d\ne\bar d$. Solving the two endpoint equations $\operatorname{Tr}(z)=\operatorname{Tr}(zd)=1$ gives $z_D=(1-\bar d)/(d-\bar d)$. The possible starts from that gap are $z_Dx^j$ for $1\le j\le D-L$. Within each block the relative weights are determined by
$$
 P(xs)\bigl(1-\operatorname{Tr}(s)\bigr)
   =P(s)\bigl(1-\operatorname{Tr}(x^L s)\bigr).
$$

The two blocks leave two unknown scalar amplitudes. The total weight gives one scalar equation. Although the first moment takes values in $E$, it supplies at most one further scalar equation.

Indeed, restrict the weights to one consecutive block by extending them by zero elsewhere. The same identity still holds pointwise. At its entering boundary the factor $1-\operatorname{Tr}(s)$ vanishes. At its exiting boundary the factor $1-\operatorname{Tr}(x^Ls)$ vanishes. Sum over $s\in E^\times$ and change variables on the left. With $M_1=\sum_{s\in E^\times}sP(s)$, the result is
$$
 \operatorname{Tr}\bigl((x^{-1}-x^L)M_1\bigr)=0.
$$
This holds for each block separately and for their sum. Since $x^{-1}-x^L\ne0$ for $q\ge5$, the kernel is one-dimensional over $\mathbf F_q$. The proposed three-by-three determinant using total weight and both coordinates of the first moment therefore vanishes identically. A fifth-site argument by this route requires an additional independent statistic or a separate restriction on either amplitude.
