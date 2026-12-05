# Critical counting profiles on long windows of one infinite Sidon set

Write $A(x)=|A\cap[1,\lfloor x\rfloor]|$ and $s(x)=\sqrt{x/\log x}$ for $x>1$.

**Window theorem.** Fix $c>0$ and a function $h$ on the positive integers with $h(N)\to\infty$ and $h(N)=o(\log N)$. There exist an infinite Sidon set $A\subseteq\mathbb N_{>0}$ and integers $N_j\to\infty$ such that, with $Y_j=\lceil N_jh(N_j)/\log N_j\rceil$,

$$
\liminf_{x\to\infty}A(x)/s(x)=0,\qquad
\lfloor c s(x)\rfloor-1\le A(x)\le\lfloor c s(x)\rfloor
\quad (Y_j\le x\le N_j, x\in\mathbb N).
$$

The scale ratio $N_j/Y_j\sim\log N_j/h(N_j)$ tends to infinity. In particular the counting measures have the macroscopic profile

$$
\sup_{0\le u\le1}\left|\frac{A(uN_j)}{s(N_j)}-c\sqrt u\right|\longrightarrow 0.
$$

This limits what can be inferred about the full liminf from such windows, even when the approximation on each window has an absolute error of one mark.

## An integer ruler with bounded gaps

For an odd prime $p$ let $e_i$ be the least nonnegative residue of $i^2\bmod p$. The finite Erdős–Turán ruler has marks $z_i=2pi+e_i$, $0\le i<p$. If $z_i+z_j=z_k+z_l$, then $2p(i+j-k-l)=e_k+e_l-e_i-e_j$ has absolute value $<2p$, so $i+j=k+l$. Reducing the equality of residue sums modulo $p$ gives $i^2+j^2=k^2+l^2\pmod p$. Since $p$ is odd, the two unordered pairs have equal products and sums in the field. They are the roots, with multiplicity, of the same monic quadratic. The indices belong to $[0,p-1]$, giving equality as unordered pairs of integers. Consecutive marks differ by between $p+1$ and $3p-1$.

Suppose an already chosen finite nonempty Sidon prefix $F$ has maximum $B$. Put $m=4B+3$, $r=2B+1$, $N=r+2mp^2$, and use the pool

$$
T=\{r+m z_i:0\le i<p\}.
$$

Its first mark is $r$, its last is $N-m(2p-1)$, and its consecutive gaps are at most $3mp$. Including $N$ as an endpoint, any real interval $(a,b]\subseteq[r,N]$ contains at least $(b-a)/(3mp)-1$ pool marks. End intervals obey this bound because with $k$ actual pool marks inside the interval, the at most $k+1$ consecutive pieces have lengths at most $3mp$.

Every subset $G\subseteq T$ can be appended. The residues of old–old, old–new, and new–new sums lie in $[0,2B]$, $[r,r+B]$, and $\{2r\}$, respectively. All these numbers are below $m$, and the three ranges are disjoint. Two equal mixed sums have equal old marks by reduction modulo $m$, after subtracting $r$. Their new marks then agree. Equal new–new sums reduce to the finite ruler identity. These checks also handle diagonal sums. The finite union assertion is formulated in [W96ResidueGluing.lean](W96ResidueGluing.lean).

## Following the counting function

Start with $F=\{1\}$. In stage $j$, hold $F,m,r$ fixed and take $p$ arbitrarily large. Put $Y=\lceil Nh(N)/\log N\rceil$ and $g(x)=c s(x)$. Then $Y\to\infty$, $Y/N\to0$, $\log Y/\log N\to1$, and

$$
\frac{\sqrt{Y\log Y}}{mp}\sim\sqrt{\frac{2h(N)}m}\longrightarrow\infty.
$$

Take $p$ large enough that $Z=\lfloor Y/2\rfloor$ exceeds $2B$ and the preceding stage's $N$, and that $|F|/s(Z)\le1/j$. Also require $\lfloor g(Y)\rfloor>|F|$. Place exactly $\lfloor g(Y)\rfloor-|F|$ new marks from $T\cap(Z,Y]$. The interval bound gives at least $(Y-Z)/(3mp)-1$ choices. The last displayed limit makes this exceed $g(Y)$.

On $[Y,N]$, $0<g'(x)\le c/(2\sqrt{Y\log Y})$ for $Y>e$. Take $p$ sufficiently large to ensure that consecutive real times at which $g$ reaches successive integers are separated by more than $3mp+2$. For each integer $k$ with $g(Y)<k\le g(N)$, round its real crossing time upwards to the first pool mark at or after it. If the crossing is past the last pool mark, omit it. The rounding delay is at most $3mp$ whenever a mark exists, and the terminal pool gap is smaller than $3mp$. As a result at most one increment is pending or omitted at any time, and two crossings never choose the same mark. This gives the window inequalities.

All new marks exceed $Z$. All later stages put their new marks above $N$, so they preserve both the window counts and $A(Z)=|F|$. Every finite collection of marks belongs to one finite Sidon stage. Infinitely many marks are added, and the times $Z_j\to\infty$ prove the zero liminf.

For $x\in[Y_j,N_j]$, $s(x)/s(N_j)=\sqrt{x/N_j}\sqrt{\log N_j/\log x}$, with the second factor tending uniformly to one. For $x<Y_j$ use $A(x)\le A(Y_j)$ and $s(Y_j)/s(N_j)\to0$. The floor convention makes no change to the uniform limit.

## General macroscopic profiles

Let $P:[0,1]\to[0,\infty)$ be continuous and nondecreasing, with $P(0)=0$. A single infinite Sidon set of zero critical liminf can realize $P$ uniformly along a subsequence, in the sense that

$$
\sup_{0\le u\le1}\left|\frac{A(uN_j)}{s(N_j)}-P(u)\right|\to 0.
$$

Use the same pool, holding the old prefix and stage number $j\ge2$ fixed while choosing $p$. Let $X_i=\lfloor iN/j\rfloor$, $0\le i\le j$, and $Z=\lfloor N/(2j)\rfloor$. In the first cell only use $(Z,X_1]$. Thereafter use $(X_{i-1},X_i]$. Prescribe the cumulative counts

$$
H_0=|F|,\qquad H_i=\max\{|F|+1,\lfloor s(N)P(i/j)\rfloor\}\quad(1\le i\le j).
$$

Put $H_i-H_{i-1}\ge0$ new marks in cell $i$. Even in the first half-cell, the pool supplies at least $(N/(2j)-2)/(3mp)-1$ marks. At fixed $m,j$ this grows proportionally to $p$, whereas $s(N)=o(p)$. Hence every prescribed increment fits for sufficiently large $p$. The additional single mark ensures the set is infinite even for the zero profile. As before take $Z>\max(2B,N_{j-1})$ and $(|F|+1)/s(Z)\le1/j$. At mesh endpoints the absolute normalized errors are at most $(|F|+1)/s(N)+1/s(N)$. At zero the error is zero. Between endpoints monotonicity increases this by at most the modulus of continuity of $P$ at $1/j$. The gaps through $Z$ give liminf zero.

One may realize every such $P$ as a subsequential profile of the same Sidon set. Take a countable uniformly dense family of nondecreasing polygonal profiles with rational vertices and repeat each member infinitely often. At stage $j$, choose a mesh fine enough that the selected profile varies by at most $1/j$ on each cell, then take $p$ sufficiently large as above. Approximate any specified $P$ by members of the family and take the corresponding increasing subsequence of stages. This universal profile assertion concerns normalized uniform errors. The one-mark window bound above was for a fixed $c$.

## Cost of distinguishing mixed pairs by residues

Suppose one tries to continue across consecutive dyadic ranks using a modulus $M$. Let $P$ be the set of residues used by the old marks, with $p=|P|>0$, and let the $n>0$ new marks lie in an integer interval of diameter $W$. Suppose they occupy $r$ residue classes. Assume that a sum residue has at most $b$ representations as an ordered old–new pair in $P\times Q$, where $Q$ is the set of the $r$ new residues. Counting all such pairs gives $pr\le bM$.

If the new marks are Sidon and their residue classes have populations $n_i$, then

$$
\sum_i {n_i\choose 2}\le \lfloor W/M\rfloor.
$$

Each pair in the sum uses a different positive multiple of $M$ of size at most $W$. As $\sum_i n_i^2\ge n^2/r$, this gives

$$
n-r\le\frac{2rW}{nM}\le\frac{2bW}{np}.
$$

For example, when there are $n$ old marks in distinct residues, mixed sum residues identify their pair of residue classes uniquely, and $W\le Cn^2\log n$, one needs at least $n-2C\log n$ new residue classes to add $n$ new marks. If the old classes have multiplicity at most $K$, the permitted deficit $n-r$ is at most $2bCK\log n$. A construction concentrating all its new marks in a single class, as in the window proof, therefore cannot iterate such rank doublings at critical width. This bound assumes the stated decoding rule for mixed pairs. Constructions can also use actual integer differences to distinguish pairs with the same residue.

For the inherited 513-mark coefficient-one prefix the last mark is 2,238,756. Horizon ten needs 512 additional marks through 11,534,336. When every old mark has a distinct residue and mixed residue sums decode uniquely, the new interval has diameter at most 9,295,579. The bound gives $512-r\le 2(9{,}295{,}579)/(512\cdot513)<71$, so at least 442 new residue classes are necessary.

The Erdős–Turán formula is classical. All ruler, congruence, and counting estimates used here are given above. The all-scale compatibility required for Erdős 1191$i$ remains open.
