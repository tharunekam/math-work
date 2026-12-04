# All weighted pair correlations and the lower-tail eighth moment

For every integer $h\ge1$ there is a stationary random binary configuration on a cycle of Singer order $v=q^2+q+1$, with exactly $q+1$ marks per sample, that has the Singer mean and covariance for every pair of real window weights. For the length $L=3qr/2$, with $q=2^{32h}$ and $r=q^{7/32}$, its lower-tail eighth moment satisfies

$$\frac{\mathbb E[(\mathbb E Z-Z)_+^8]}{r^4}\;\ge\;2^{12h}/16.$$

Thus stationarity, binary values, fixed sample size, and the entire collection of ensemble pair correlations leave the needed moment uncontrolled. The construction preserves the unique-difference counts in expectation over samples. A Singer difference set satisfies each of them separately in every sample obtained by translation or unit dilation.

## Construction

Set $s=2^{16h}$, $q=s^2$, $r=2^{7h}$ and $m=4r$. Then $m\mid s$ and $2m\le s$. Use the projective plane over the field with $q$ elements, containing the subfield with $s$ elements. Partition the affine $x$-axis into its $s$ additive subfield cosets. Partition the $y$-axis into groups $S$ of $m$ additive subfield cosets each. The Cartesian products

$$B=(a+\mathbb F_s)\times S$$

partition all $q^2$ affine points into $q/m$ blocks of size $H=mq$. Place each block consecutively, in any internal order, on a cycle of length $v$. Put the $q+1$ points at infinity on its remaining positions. Choose a projective line uniformly, mark the positions of its $q+1$ points, then translate the labeling by a uniform independent cyclic shift. This defines a stationary binary process with exactly $q+1$ marks in each sample. Each sample has a single labeling for all interval lengths, shifts and overlapping windows.

## Pair correlations

A projective point lies on $q+1$ of the $v$ lines. Any two distinct projective points lie on one common line. These two incidence counts hold for every assignment of the points to positions and after any rotation. Consequently the indicator $X_i$ has mean $(q+1)/v$ everywhere, and $\mathbb E[X_i X_j]=1/v$ at every pair $i\ne j$. For arbitrary real weights, $Z_f=\sum_i f_i X_i$ therefore obeys

$$\operatorname{Cov}(Z_f,Z_g)=\frac qv\left(\sum_i f_i g_i-\frac{(\sum_i f_i)(\sum_i g_i)}v\right).$$

These are exactly the correlations of uniformly translated Singer marks. The companion Lean module derives that formula for an individual perfect difference set from unique nonzero differences.

## Deficient windows

There are at least $q(s-m)$ lines missing each block. For a fixed slope $c\in\mathbb F_s$, the line $y=cx+b$ misses $B$ whenever $b$ lies outside $S-ca$. Indeed, $c\mathbb F_s\subseteq\mathbb F_s$ and $S$ is a union of its cosets. This gives $q-ms$ allowable intercepts at each of $s$ slopes, including slope zero. Their product is $q(s-m)$.

At least $(q/m)(H-L+1)\ge q^2/2$ cyclic starts have their entire $L$-window contained in one block. For each such start, uniform choice of line gives an empty window with probability at least $q(s-m)/v$. Using $v\le2q^2$ and $s-m\ge s/2$, the independent choice of rotation and line gives

$$\Pr[Z=0]\;\ge\;\frac{q^2}{2v}\frac{q(s-m)}v\;\ge\;\frac1{16s}.$$

The mean equals $(q+1)L/v=(3r/2)(1-1/v)\ge r$. Empty windows alone therefore contribute at least $r^8/(16s)$ to the negative eighth moment. Since $r^4/s=2^{12h}$, this proves the assertion.

## Implication for the Sidon problem

The order of points matters to higher moments even when every window is an actual consecutive interval in a stationary binary configuration. An argument for Singer windows that only uses the complete two-point law, stationarity, and fixed cardinality also applies to this construction and cannot establish the required eighth-moment bound. The remaining distinction is samplewise rigidity of every nonzero difference, or stronger algebraic properties of the Singer orbit. Erdős 30 and the uniform Singer moment estimate remain open here.

## Exact diagnostics

The accompanying Python program constructs the finite fields of orders 4, 16 and 64 by binary polynomial arithmetic, enumerates all projective lines, and checks every cyclic lag. It computes the entire line/window occupancy histogram for each case. The general proof above applies to the infinite family, independently of these finite checks. In the three diagnostic labelings no individual line was a perfect cyclic difference set, while every nonzero lag had its required ensemble count. This illustrates exactly where the transfer to individual Singer sets fails.
