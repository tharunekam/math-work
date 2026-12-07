# Uniform lattice index of the moment graph of an integer Sidon row

Fix $h,d\ge1$. Let $A$ be any $n$-site integer $B_h$ set with $n\ge d+1$ and diameter $N\le Dn^h$, where $D\ge1$. Write $m=d(d+1)/2$. The gcd
$$
 \Delta=\gcd_{x_0<\cdots<x_d\ \in A}\ \prod_{i<j}(x_j-x_i)
$$
satisfies $\Delta\ll_{h,d,\epsilon} D^{m+\epsilon}$ for every $\epsilon>0$. In particular, it is bounded uniformly in the row length at fixed $D$. Scaling any fixed row of at least $d+1$ sites multiplies this gcd by the $m$th power of the dilation, so the leading exponent of $D$ is sharp.

The integer $\Delta$ is the index in $\mathbb Z^d$ of the affine difference lattice of $(x,x^2,\ldots,x^d)$ on $A$. The standard determinant-divisor description of the index of a full-rank integer matrix gives this: subtract the row of one chart point from all the others and apply the Vandermonde determinant formula. The gcd over determinants using a fixed base equals the gcd over all $(d+1)$-site determinants by multilinearity.

The [sharp density bound](SharpPhysicalMomentLatticeIndex.md) removes the loss in the exponent and gives a stronger bound on long primitive rows.

## Simultaneous prime powers

For each $p^e\parallel\Delta$, set $t_p=\lceil e/m\rceil$. The set $A$ occupies at most $d$ residues modulo $p^{t_p}$. Otherwise choose $d+1$ sites distinct modulo that prime power. Every pair difference has valuation at most $t_p-1$, so the Vandermonde product has valuation at most $m(t_p-1)<e$. Consequently, modulo $Q=\prod_{p\mid\Delta}p^{t_p}\ge\Delta^{1/m}$, at most $R=d^{\omega(\Delta)}$ residue classes are occupied.

A residue class containing $b$ sites has at least $b^h/h!$ distinct $h$-sums, all in one class modulo $Q$ within span $hN$. Hence $b^h\le h!(hN/Q+1)$, and
$$
 n^h\le h!R^h(hDn^h/Q+1).
$$
If $n^h\ge2h!R^h$, this implies $\Delta^{1/m}\le Q\le 2h\,h!D R^h$. If $n^h<2h!R^h$, the crude determinant bound $\Delta\le N^m\le D^m n^{hm}$ gives $\Delta^{1/m}\le 2h!D R^h$ directly. Thus in either case
$$
 \Delta^{1/m}\le 2h\,h!D\, d^{h\omega(\Delta)}.
$$
For fixed $c$ and any $\eta>0$, $c^{\omega(k)}\ll_{c,\eta}k^\eta$: split primes at $c^{1/\eta}$. This proves the displayed bound.

## Volume of a progression containing a moment graph

Suppose a proper progression with exactly $d$ independent generators in $\mathbb Z^d$ contains the entire moment graph of $A$. Its generating lattice contains every difference, so its determinant is a divisor of $\Delta$. For $n\ge2(d+1)$, choose $d+1$ sites at evenly separated ranks, with gaps of at least $\lfloor(n-1)/d\rfloor$ ranks. The elementary local $B_h$ count on the intervening intervals shows their physical pairwise distances are $\gg_{h,d}n^h$ for sufficiently large $n$. Their simplex in moment space has $d$-volume $\gg_{h,d} n^{hm}$ by the Vandermonde formula. The enclosing real parallelepiped has volume at most its number of lattice slots times its lattice determinant. Its number of slots is therefore
$$
 \gg_{h,d,\epsilon} D^{-m-\epsilon} n^{hm}.
$$
In particular a two-generator progression containing the parabolic graph of a cubic-span $B_3$ row needs $\gg_{D,\epsilon}n^9$ slots. This rules out a quadratic chart inside an ordinary planar lattice box with $O_D(n^3)$ slots. Higher-rank generalized progressions can project sparsely into that plane and are outside this conclusion.

## Denominators of polynomial relabelings

If a rational polynomial of degree at most $d$ is integer-valued on $A$, its reduced common coefficient denominator $q$ divides $\Delta$ by Lagrange interpolation or the integer determinant identity. A sharper estimate holds for long rows: for every $\epsilon>0$ there is $C_{h,d,\epsilon}$ such that
$$
 n>C_{h,d,\epsilon}(1+D)^\epsilon \quad\Longrightarrow\quad
 q\ll_{h,d,\epsilon}D^{d+\epsilon}.
$$
To prove it, write $F/q$ with $F\in\mathbb Z[X]$ and $\gcd(q,\text{all coefficients of }F)=1$. For $p^e\parallel q$ one has $F(x)\equiv0\bmod p^e$ throughout $A$. Put $t=\lceil e/d\rceil$. If there were $d+1$ distinct residues modulo $p^t$, interpolate $F$ on these sites. Every interpolation denominator has valuation at most $d(t-1)<e$, and each numerator contains $F(x_i)$, divisible by $p^e$. All resulting coefficients would be divisible by $p$ in $\mathbb Z_{(p)}$, contrary to primitivity. Thus $A$ occupies at most $R=d^{\omega(q)}$ residues modulo some $Q\ge q^{1/d}$.

In the case $n^h\ge2h!R^h$ the same capacity bound gives $q^{1/d}\ll_h D d^{h\omega(q)}$, hence $q\ll D^{d+\epsilon}$. In the other case, $n\ll_h d^{\omega(q)}\ll_{\eta,h,d}q^\eta$. Using $q\mid\Delta$ and $\Delta\le D^m n^{hm}$ then gives $n\ll_{\eta,h,d}D^{m\eta/(1-hm\eta)}$. Taking $\eta$ small excludes this case under the stated length assumption. Scaling a long row by $t$ allows the observable $x^d/t^d$, explaining the leading exponent $d$.

All statements are finite and concern actual integer sites. They use the $B_h$ property only through its local counting bound in arbitrary residue classes.

## A bounded-size, deletion-stable witness for the lattice index

A bounded number of full-size determinants already suffices. For every fixed $h,d,D$ and every integer $t>h$, there exist constants $c,C>0$ such that every sufficiently long row as above has at least $cn$ pairwise vertex-disjoint collections of $t(d+1)$ sites. Each collection gives $t$ Vandermonde determinants, each of size at least $c n^{hm}$, whose common gcd is at most $C$. For $B_3$ rows, four separated moment simplices suffice in each collection, for every fixed degree $d$. No single determinant of bounded size is needed.

Choose $d+1$ separated rank intervals, each with $\gg_d n$ sites and with gaps of $\gg_d n$ intervening ranks. Sample one vertex from each interval for each of $t$ simplices, without replacement. We can also exclude previously used sites as long as at most a sufficiently small fixed proportion of all sites has been removed. The local $B_h$ bound on the intervening original sites forces every sampled simplex determinant to be $\gg_{h,d} n^{hm}$. For any modulus $2\le q\le N$, a single residue occupies at most $O_h((N/q)^{1/h})$ sites globally. A conditional sample in a specified rank interval therefore hits a prescribed residue with probability at most $C_{h,d}D^{1/h}q^{-1/h}$, uniformly in the prior choices and deletions.

For each $p^e$, if a sampled determinant is divisible by $p^e$ some edge of its simplex has both endpoints congruent modulo $p^{\lceil e/m\rceil}$. Moduli greater than $N$ are impossible for distinct vertices. Take a union over its $m$ edges, then sample each simplex in succession. For $G$ the gcd of the $t$ determinants this gives
$$
 \Pr(p^e\mid G)\le
 \bigl(m C_{h,d}D^{1/h}\bigr)^t\,
 p^{-\lceil e/m\rceil t/h}.
$$
Consequently $\mathbb E\log G=\sum_{p,e}(\log p)\Pr(p^e\mid G)$ is uniformly bounded: each integer ceiling occurs $m$ times and $t/h>1$. At least half the samples have $\log G$ below twice this uniform bound. Choose such a collection, delete its sites and repeat while a small fixed fraction has been removed. This proves the stated linear disjoint packing. More generally Minkowski's inequality gives bounded $L^r$ norm of $\log G$ for $1\le r<t/h$ under the same experiment.
