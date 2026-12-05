# Finite simultaneous arithmetic clearance near almost every old vertex

Let $E\subset[t,t+L]\cap\mathbb Z$ be an ordinary $B_3$ set of $n\ge2$ vertices. Fix integers $1\le w\le L$, $M\ge1$, $k\ge0$, $s\ge2$, arbitrary real frequencies $\alpha_1,\dots,\alpha_k$, and $0<\eta\le1$. Define
\[
 B=M(2+\lceil2L/w\rceil)s^k,\quad
 W=1+4w/M,\qquad r=\left\lfloor(\eta n/(4096B))^3\right\rfloor .
\]
Suppose $B\le \eta n/4096$. For all but at most $\eta n$ vertices $a\in E$ there are at least $n^3/(64B)$ distinct sites $y=a+d$, all of which satisfy
\[
 r<|d|\le2w,\qquad M\mid d,\qquad
                \|\alpha_i d\|_{\mathbb R/\mathbb Z}\le2/s\quad(1\le i\le k).
\]
At each such $y$ there are at least $\eta n^4/(4096 B^2 W)$ pairwise vertex-disjoint ordinary representations
\[
                            y=v+p_1+p_2-q_1-q_2
\]
using five vertices of $E$. In every representation all seven integers $a,y,v,p_1,p_2,q_1,q_2$ are pairwise more than $r$ apart. The sites $y$ are excluded from every $B_3$ extension of $E$. The parameters, frequencies and modulus can be chosen separately for each individual finite set.

## Binning both pair sums and reference vertices

For an integer record its ordinary bin of $w$ consecutive sites, its residue modulo $M$, and for each frequency the index of one of $s$ equal half-open arcs containing its phase. In the span of all two-sums at most $B$ combined bins occur; the same bound applies to single vertices. Apart from at most $\eta n$ exceptions, a reference vertex $a$ belongs to a singleton bin with $m\ge\eta n/B$ vertices. Any member $v$ in this bin satisfies $|v-a|\le w$, $M\mid(v-a)$, and $\|\alpha_i(v-a)\|\le1/s$.

There are $\binom n2\ge n^2/4$ distinct unordered sums of two different vertices. Cauchy-Schwarz gives at least $n^4/(16B)$ oriented rows of pairs $(P,Q)$ with their sums in the same combined bin. Their shift satisfies the same physical, congruence and phase bounds as $v-a$.

Write $\omega=\sup_z |E\cap[z-r,z+r]|$. Since $r\ge1$, triple-sum packing within length $2r$ gives $\omega\le(36r+6)^{1/3}\le4r^{1/3}\le\eta n/(1024B)$. At least $m-\omega\ge m/2$ anchors $v$ in the singleton bin are farther than $r$ from $a$.

Fix one such $v$. Delete from the pair rows those in which two of the four old inputs are within $r$, or one input lies within $r$ of either $a$ or $v$. Even with ordered inputs, any one restriction costs at most $n^3\omega$ whole four-tuples. The six internal and eight external restrictions cost at most $14n^3\omega$. The surviving inputs are distinct and give proper pair rows.

For a fixed nonzero shift, the positive supports of proper rows are pairwise disjoint, and the same holds for the negative supports. For otherwise subtract the shared vertex and apply $B_3$ to the resulting equal triple sums, forcing a shared entry within one row. At zero there are no proper rows. Consequently at most $n/2$ remaining rows have any given shift.

Now set $y=v+\sum P-\sum Q$. Requiring separation of $y$ from $a$ and $v$ deletes at most $(2r+1)n$ rows combined, by the fixed-shift estimate. To require separation from one of the four inputs, fix that input and the integer discrepancy between it and $y$, of magnitude at most $r$. The other three inputs give a prescribed signed $2-1$ (or $1-2$) value, since $v$ is fixed. They are distinct and proper, so there are at most two ordered presentations by $B_3$. The four input restrictions together cost at most $8n(2r+1)$. Thus the remaining number of rows for this $v$ is at least
\[
              n^4/(16B)-14n^3\omega-9n(2r+1)\ \ge\ n^4/(32B).
\]
For the last inequality use $14/1024<1/64$, $2r+1\le3r$, and $r\le(n/(4096B))^3$. Each output obeys all the asserted conditions, by adding the differences $v-a$ and $\sum P-\sum Q$.

## Matching at the output sites

There are at least $mn^4/(64B)$ anchored rows and at most $W$ possible integer output sites by the physical and congruence conditions. Sites with fewer than $mn^4/(128BW)$ rows receive at most half this total. Each other site contributes at most $mn/2$ rows, by the per-shift bound for each anchor. Therefore there are at least $n^3/(64B)$ sites at the threshold.

At one such site there are at least $mn^4/(384BW)$ different five-element supports. The negative pair sum is determined by the five elements and $y$, hence pair uniqueness determines the pair; the anchor can be any of the three positive vertices. Each vertex lies in at most $3n/2$ of the resulting supports: fixing it as a positive input leaves a proper pair shift, and fixing it as a negative input allows at most $n$ choices for its partner, which fixes the positive triple. Greedy matching loses a factor at most $15n/2$. This gives at least $mn^3/(2880BW)$ disjoint representations and implies the displayed bound since $m\ge\eta n/B$. A $B_3$ extension cannot contain $y$, because the six distinct integers in any witness give different triples of the same sum.

## Growing phase information

For cubic clouds $L\asymp n^3$, the bound applies when the combined partition size $M(L/w)s^k$ grows as a power of $n$. If $k=0$, $w$ is a fixed fraction of $L$ and $M\asymp n^\theta$, $0<\theta<1$, then for a proportion $1-\eta$ of old reference vertices one gets $\gg L/M$ sites in their exact residue class, each with $\gg n^{1-\theta}$ disjoint witnesses whose seven entries are pairwise separated by $\gg n^{3(1-\theta)}$. All implicit constants here may depend on $\eta$, the physical window fraction and the cubic bounds. The physical window fraction may also tend to zero using the full formulas above.

Alternatively, with $M=1$, fixed $s,w/L$, and $s^k\le n^\theta$ for $0<\theta<1/2$, one gets $\gg n^{1-2\theta}$ disjoint witnesses at each of $\gg n^{3-\theta}$ nearby sites, simultaneously meeting all $k$ phase tests. This allows a number of arbitrary moving frequencies proportional to $\log n$. The witness counts, minimum distance and number of sites explicitly track the price of physical localization and of growing modular or phase resolution. The discrepancy with the reference integer remains nonzero.
