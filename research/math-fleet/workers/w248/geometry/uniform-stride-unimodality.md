# Uniform unimodality of every sufficiently large stride

Let $g_d(n)$ denote the literal cardinality of the registered shortest-word sphere in $\mathrm{SL}_2(\mathbb Z/n\mathbb Z)$ for $S,S^{-1},T,T^{-1}$. There is an integer $K$ such that, for every $n\ge2$, every $k\ge K$, and every $r\ge0$, the sequence

$$
g_r(n),\ g_{r+k}(n),\ g_{r+2k}(n),\ldots
$$

is unimodal, including all its trailing zeros. All four quantifiers are uniform; the same $K$ works for every modulus and starting radius. The registered conjecture asks for the conclusion at stride one.

## Expansion on either side of the median radius

For these exact fixed generators, the full finite congruence Cayley graphs have a common positive vertex-expansion constant. Equivalently, one can choose a single positive integer $M$ such that every set $X$ of at most half the vertices has at least $|X|/M$ exterior neighbours. The equivalence with the usual edge-expansion definition uses the uniform degree bound four. Uniform expansion for all levels, with any fixed finite generating set of $\mathrm{SL}_2(\mathbb Z)$, is Corollary 2.13 of Lubotzky's survey. [Lubotzky, *Expander graphs in pure and applied mathematics*, Corollary 2.13](https://www.cs.princeton.edu/~zdvir/expanders/lubotzky%20survey.pdf#page=13)

Fix a modulus. Write $B_d$ for its radius-$d$ ball and $U_d$ for the complement. Let $m$ be the first radius for which $|B_m|>|G|/2$. The graph is finite and connected. Write $h_d=|B_d\setminus B_{d-1}|$, with $h_0=1$. The exterior neighbours of $B_i$ form precisely the next sphere. The exterior neighbours of $U_i$ form a subset of the current sphere: an edge from distance greater than $i$ to distance at most $i$ has endpoint distances $i+1$ and $i$. Consequently

$$
|B_i|\le M h_{i+1}\quad(i<m),\qquad |U_i|\le M h_i\quad(i\ge m).
$$

The second inequality also holds beyond the diameter, where both sides vanish.

## A stride bound using only integers

Take $K=M^2+1$, $k=t+1\ge K$. If $d+k\le m$, each of the $t$ successive sphere gains from $B_d$ to $B_{d+t}$ satisfies $M h_{d+i+1}\ge|B_{d+i}|\ge |B_d|$. Adding gives

$$
M|B_{d+t}|\ge (M+t)|B_d|\ge M^2|B_d|.
$$

At the next step, $Mh_{d+k}\ge|B_{d+t}|\ge M|B_d|$. Thus $h_{d+k}\ge h_d$.

If $d\ge m$, run the same argument in reverse from $U_{d+t}$ to $U_d$. For each step $M h_i\ge|U_i|\ge|U_{d+t}|$, so $|U_d|\ge M|U_{d+t}|$. Since $M h_d\ge |U_d|$ and $h_{d+k}\le|U_{d+t}|$, this gives $h_{d+k}\le h_d$.

An arithmetic progression has at most one consecutive pair of indices strictly straddling $m$. Before that pair the sequence increases weakly, and after it the sequence decreases weakly. Either comparison across that pair yields a peak at one of its endpoints. This proves the assertion. The bound $M^2+1$ makes no claim of optimality.

## Location and size of every largest sphere

The median sphere already contains a positive fraction of the entire group, uniformly in the modulus. The degree bound four gives $|B_m|\le5|B_{m-1}|$, and $\lvert B_m\rvert>|G|/2$. Expansion gives $h_m\ge|B_{m-1}|/M>|G|/(10M)$. Applying expansion repeatedly on the two sides of $m$ bounds $h_{m-j}$ and $h_{m+j}$ above by a constant times $|G|(1+1/M)^{-j}$. Thus every largest sphere occurs within a number of radii of $m$ bounded uniformly in $n$.

Using $|G_n|>n^3/2$ and the integral Fibonacci ball bound $|B_{G_n}(d)|\le C\varphi^d$, where $\varphi=(1+\sqrt5)/2$, every global peak radius $P(n)$ satisfies the sharper estimate

$$
P(n)\ge\frac{3\log n-O(1)}{\log\varphi}.
$$

In particular, the sharp-onset family still has an unbounded logarithmic gap between its first horizontal translation edge and every global peak. Uniform expansion supplies the long-stride comparisons throughout the premedian and postmedian regions. The signs of the individual consecutive comparisons in those regions require additional information about the arithmetic spheres.
