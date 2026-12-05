# How far a strict local maximum can lie before every largest sphere

Let $g_d(n)$ be the cardinality of the radius-$d$ sphere for the generators $S,S^{-1},T,T^{-1}$ of $G_n=\mathrm{SL}_2(\mathbb Z/n\mathbb Z)$. Define $U_0=0$, $U_1=1$, and $U_{k+1}=11U_k-U_{k-1}$. Put $n_k=3U_k$ and $u_k=U_k-U_{k-1}$. For $k\ge2$, the W248 central-distance calculation places the strict local maximum $u_k I$ at radius $8k$. For $k\ge36$, **every sphere of maximum cardinality has radius at least $9k+1$**. The difference between these radii is at least $k+1$.

## Diameter

Every matrix in $G_n$ for $n\ge3$ has word length at most $6\lfloor n/2\rfloor+5$. Let its first column be $(a,c)^t$. For each prime $p\mid n$, choose $e_p$ modulo $p$ such that $a+e_p c$ is nonzero modulo $p$. When $p\mid c$, primitivity gives $p\nmid a$. Otherwise exactly one residue is forbidden. The Chinese remainder theorem gives a residue $e$ modulo $n$ meeting these conditions. Thus $v=a+ec$ is a unit.

After left multiplication by $T^e$, let $w$ be the upper-right entry. Left multiplication by $L^{-c/v}$, where $L^t=ST^{-t}S^{-1}$, zeros the lower-left entry. The new lower-right entry is $v^{-1}$ by the determinant condition. Left multiplication by $T^{-wv}$ then gives $D(v)=\operatorname{diag}(v,v^{-1})$. Direct multiplication gives

$$
D(v)=T^v L^{-v^{-1}}T^vS .
$$

Each residue used as an exponent has an integral representative of absolute value at most $\lfloor n/2\rfloor$. The three elimination operations therefore cost at most $3\lfloor n/2\rfloor+2$ letters, and the displayed diagonal spelling costs at most $3\lfloor n/2\rfloor+3$. Reversing the elimination gives the claimed diameter bound and proves that every element is reachable.

## A large sphere

There are $n^2\prod_{p\mid n}(1-p^{-2})$ primitive first columns by inclusion–exclusion. For any such column, $(b,d)\mapsto ad-cb$ maps the two-dimensional residue module onto the residue ring and has a kernel of size $n$. Each primitive column consequently admits exactly $n$ determinant-one completions. Thus

$$
|G_n|=n^3\prod_{p\mid n}(1-p^{-2})>\frac{n^3}{2}.
$$

Indeed, multiplying all the factors $1-j^{-2}$ for $2\le j\le n$ gives $(n+1)/(2n)$ by telescoping. Dropping the factors for $j$ other than the prime divisors of $n$ only increases this lower bound. By the diameter estimate there are at most $3n+6\le5n$ nonempty spheres. At least one sphere has cardinality strictly greater than $n^2/10$.

## The early spheres

Set $r=13/8$, so $r^2>r+1$. In the integral projective modular group the sphere sizes for $s,t,t^{-1}$ start $1,3,6,10$ and obey $h_j=h_{j-1}+h_{j-2}$ for $j\ge4$. The tree-of-hexagons calculation gives this recurrence by following the two entrance edges of each successive hexagon, whose minima increase by one and two. The first four values and induction give $h_j\le4r^j$. The projective ball of radius $d$ consequently has size less than $4r^{d+1}/(r-1)$. Every finite word lifts letter-for-letter to an integral word of the same length. Each projective integral matrix has two determinant-one integral lifts. Hence, for every modulus,

$$
|B_{G_n}(d)|<\frac{8r}{r-1}r^d=\frac{104}{5}r^d<21r^d.
$$

[The predecessor's calculation of the integral projective sphere series](https://github.com/tharunekam/math-work/blob/277cef904c4ba684cc930a297acf6683f4d8746f/research/math-fleet/workers/w03/runs/20261203T1025Z-mo515077/theory/STRUCTURE.md)

## Comparison along the central-distance family

The $U_k$ are nondecreasing, so $U_{k+1}=11U_k-U_{k-1}\ge10U_k$ for $k\ge1$. Therefore $n_k\ge3\cdot10^{k-1}$. Direct integer comparison gives $13^9<80\cdot8^9$ and $3\cdot5^{36}>7000\cdot4^{36}$. For every $k\ge36$ this yields

$$
21r^{9k}<21\cdot80^k<\frac9{1000}\,100^k\le\frac{n_k^2}{10}.
$$

Every sphere of radius at most $9k$ is contained in that ball of radius $9k$. The large sphere obtained above is strictly larger than each of them. Hence every global maximum of $g_d(n_k)$ occurs at a radius at least $9k+1$.

The exact distances and the bound on the largest spheres leave open whether a layer-size decrease can be followed by an increase. 
