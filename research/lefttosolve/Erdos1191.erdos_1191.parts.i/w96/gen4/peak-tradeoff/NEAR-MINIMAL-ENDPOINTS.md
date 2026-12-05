# How frequently can a difference have an almost minimal endpoint?

Let $A\subseteq\mathbb N_0$ have at most one representation of every positive difference. A perfect difference set has exactly one. Write $a_d$ for the larger endpoint when a representation exists and put
$$
 H(N,s)=\#\{1\le d\le N : a_d\text{ exists and }a_d\le(1+s)d\}.
$$
Take $s=s_N>0,\ s\to0$, and $X=sN\to\infty$. All upper bounds below hold uniformly in $A$, including finite rulers that vary with $N$.

| Assumption | Consequence |
| --- | --- |
| Any such $X$ | $H(N,s)\le(2/\pi+o(1))\sqrt{NX}$. |
| $X/\sqrt N\to\infty$ | $H(N,s)\le(1/\pi+o(1))\sqrt{NX}$. |
| $X/\sqrt N\to0$ | There are finite rulers with $H(N,s)\ge(11/(8\sqrt6)-o(1))\sqrt{NX}$. |
| $X/\sqrt N\to\lambda<\infty$ | For a residual family of perfect difference sets, $\limsup_N H(N,s)/\sqrt{NX}\ge(1/(2\sqrt2)-\lambda/16)_+$. |

The residual statement holds for each prescribed gauge, also simultaneously for any given countable list. Thus $1/\pi$ cannot hold uniformly below the scale $\sqrt N$, even for perfect sets. It already fails at $X\sim\lambda\sqrt N$ whenever $0<\lambda<16(1/(2\sqrt2)-1/\pi)$. The estimates leave a gap between the small-scale upper and lower constants.

## Two differently scaled windows

Set $Y=(1+s)N$, $E=A\cap[0,X]$ and $L=A\cap(X,Y]$. For a counted pair $x<y$ one has $x\le X$, $y\le Y$ and $x/X\le y/Y$. Pairs with both endpoints in $E$ contribute at most $\binom{|E|}{2}\le X$, which is $o(\sqrt{NX})$. Also $|A\cap[0,Z]|\le1+\sqrt{2Z}$ by uniqueness of positive differences.

For $B$ equal to $E$ or $L$ use the respective scale $Z=X$ or $Y$, and a positive integer width $h_B$. Define
$$
 f_B(u)=\frac{\sqrt Z}{h_B}\sum_{b\in B}{\bf1}_{[b/Z,(b+h_B)/Z)}(u).
$$
Each mark contributes mass $1/\sqrt Z$. The diagonal terms in $\int f_B^2$ sum to $|B|/h_B$. Each internal positive gap $d<h_B$ contributes $2(h_B-d)/h_B^2$. This expression is independent of the normalization scale $Z$.

With separate widths satisfying $\sqrt Z/h_B\to0$ and $h_B/Z\to0$, both functions have squared norm at most $1+o(1)$. If $X/\sqrt Y\to\infty$, choose one common width with $\sqrt Y/h\to0$ and $h/X\to0$. A positive gap occurs in at most one of the two disjoint mark sets. Hence
$$
 \|f_E\|_2^2+\|f_L\|_2^2
 \le (|E|+|L|)/h+(h-1)/h\le1+o(1).
$$

Put $\epsilon=\max(h_E/X,h_L/Y)\to0$. The two smeared coordinates of each fast pair satisfy $u\le v+\epsilon$ and belong to $[0,1+\epsilon]$. Integrating $f_E(u)f_L(v)$ over that enlarged triangle therefore majorizes the cross count divided by $\sqrt{XY}$. Compared on $[0,1+\epsilon]^2$ to the ordinary triangle $0\le u\le v\le1$ extended by zero, the two kernels differ on a set of area $O(\epsilon)$. Their operator norms differ by at most the Hilbert–Schmidt norm $O(\sqrt\epsilon)$. The ordinary Volterra integration operator on $[0,1]$ has norm $2/\pi$. Thus the cross count divided by $\sqrt{XY}$ is at most $(2/\pi+o(1))\|f_E\|_2\|f_L\|_2$. Separate bounds give the first coefficient, while a common width gives $\|f_E\|_2\|f_L\|_2\le1/2+o(1)$. Finally $Y/N\to1$. [Classical Volterra norm](https://doi.org/10.1216/jiea/1181074282) · [Fixed-slope endpoint bound](ENDPOINT-DENSITY.md).

## Finite witnesses below the square-root scale

An interval of length $D\to\infty$ contains an integer Sidon ruler with $(1-o(1))\sqrt D$ marks asymptotically uniform on that interval after rescaling. For example choose $p(p-1)\le D$ with $p\sim\sqrt D$, using the prime number theorem. Take the standard representatives of the cyclic CRT ruler $(i,g^i)$ for $i\bmod p-1$. To verify uniformity directly, each nontrivial Fourier coefficient of the unnormalized ruler has modulus at most $\sqrt p$: its squared modulus is $p-1$ plus the product of the two character sums over the nonzero CRT coordinates. Each such sum is $-1$ for a nontrivial character, or the size of that nonzero coordinate set for a trivial character. All normalized nonconstant Fourier coefficients tend to zero. Fixed interval equidistribution follows. [Ruzsa's construction](https://doi.org/10.4064/aa-65-3-259-282).

Fix a small $\eta>0$. Use independent such rulers $E_0$ in $[0,3X/4]$ and $L_0$ in $[(1/2+\eta)N,N]$. Delete from $L_0$ one upper endpoint for each internal gap that is a gap of $E_0$. There are $O(X)=o(\sqrt N)$ deletions. Late/early cross gaps exceed all internal gaps, since the smallest cross gap is at least $(1/2+\eta)N-3X/4$ and the late diameter is at most $(1/2-\eta)N$. Two equal cross gaps would yield an internal gap common to both sets unless they coincide as ordered pairs. The union is therefore Sidon.

All cross gaps are at most $N$. In the scaling $u=x/X,\ v=y/N$, the fast criterion is $(1+s)u\le v$. Its limiting boundary has zero product measure. Deleting $o(\sqrt N)$ late marks changes the count by $o(\sqrt{NX})$. As $\eta\downarrow0$, for independent uniform $u\in[0,3/4]$, $v\in[1/2,1]$ the fraction with $u\le v$ is $11/12$. The two populations contribute $\sqrt{3/8}\sqrt{NX}$, giving $11/(8\sqrt6)\sqrt{NX}$. A diagonal choice of $\eta\to0$ gives the asserted liminf for finite witnesses.

## Preserving an arbitrary prefix

Let a nonempty finite Sidon cylinder prescribe all marks and absences through $B$; write its mark set as $F$. The empty-prefix case is covered by the same construction. With $\eta>0$ fixed, choose a dense early ruler in $[(1/4+\eta)X,(1/2-\eta)X]$. For large $X$, its least mark exceeds $B$, and its least cross gap to $F$ exceeds both the early diameter and $B$. Delete at most $\binom{|F|}{2}$ early upper endpoints to remove coincidences of internal gaps. This preserves a Sidon prefix with $(\sqrt{1/4-2\eta}-o_F(1))\sqrt X$ new marks $E$.

Put a dense late ruler in $[(1/2+\eta)N,N]$. Its least cross gap to $F\cup E$ exceeds both the late diameter and $\max(F\cup E)$. Each previously represented positive gap costs at most one late upper endpoint. There are at most $\binom{|F|+|E|}{2}\le(1/8+o_F(1))X$ such gaps. Hence the late population divided by $\sqrt N$ is at least $(\sqrt{1/2-\eta}-\lambda/8-o_F(1))_+$. Every early/late pair satisfies $(1+s)x/X\le y/N$ and $y-x\le N$. The product of these two populations counts distinct fast gaps. Letting $\eta\downarrow0$ gives the claimed constant.

For completeness, the space of all Sidon subsets is closed in the product space of subsets of $\mathbb N_0$, since each failure has a finite witness. Each finite fast-count witness above is open and persists under every Sidon extension. For each desired lower bound strictly below the limiting constant and each starting horizon, the union of its witness cylinders is dense by the construction. Requiring a gap $d$ also defines an open dense set: if it is missing, insert a pair $z,z+d$ beyond the cutoff and beyond all old sums and differences. Distinct mixed differences either differ by an old positive gap or would force the missing $d$ to be old. Taking the countable intersection gives the perfect-set conclusion. [Classical completion and finite-prefix constructions](../two-stride/PERFECT-GAP-HORIZONS.md).

## An endpoint condition indexed by the actual difference

For fixed $0<\beta<1$, let $F_\beta(N)$ count represented $d\le N$ with $a_d-d\le d^\beta$. This uses the same growth function at every cutoff. Write $b_\beta$ for the $L^2[0,1]$ norm of the operator
$$
 (T_\beta f)(v)=\int_0^{v^\beta} f(u)\,du.
$$
Uniformly over finite Sidon rulers,
$$
 \limsup_{N\to\infty}\frac{F_\beta(N)}{N^{(1+\beta)/2}}
 \le
 \begin{cases}
 b_\beta,&0<\beta\le1/2,\\
 b_\beta/2,&1/2<\beta<1.
 \end{cases}
$$
Indeed take $X=N^\beta,\ Y=N+X$. Then $x\le d^\beta\le y^\beta$, so that $u=x/X\le(Y/N)^\beta v^\beta$ for $v=y/Y$. Thickening the two scaled coordinates by $o(1)$ changes the area of this kernel by $o(1)$, by uniform continuity of $v^\beta$. The rest of the two-window proof applies with $b_\beta$ in place of $2/\pi$. For each fixed infinite Sidon set the corresponding normalized liminf is zero. The product bound $F_\beta(N)\le A(N^\beta)A(2N)$ and $A(N^\beta)=O(N^{\beta/2})$ suffice, because the classical Sidon upper-density theorem gives a subsequence with $A(2N)/\sqrt N\to0$. The same liminf conclusion holds for $H(N,s)/\sqrt{NX}$ in the first table. [Classical Sidon counting theorem and perfect difference sets](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/combinatorica.pdf).

The norm has a closed form. If $j_{\alpha,1}$ denotes the first positive zero of $J_\alpha$, then
$$
 b_\beta=\frac{2\sqrt\beta}{(1+\beta)j_{-1/(1+\beta),1}}.
$$
To verify it put $G(u)=\int_0^u f(t)\,dt$. Then $\|T_\beta f\|_2^2=\int_0^1 G(u)^2u^{1/\beta-1}\,du/\beta$ and $\|f\|_2^2=\int_0^1(G')^2$. The positive minimum $\lambda$ of the reciprocal Rayleigh quotient exists by compactness of bounded sets of $H^1[0,1]$ in $C[0,1]$ with $G(0)=0$. Its equation is $-G''=(\lambda/\beta)u^{1/\beta-1}G$ with $G'(1)=0$. Set $\rho=(1+\beta)/(2\beta)$, $\nu=\beta/(1+\beta)$, and $z=\sqrt{\lambda/\beta}/\rho$. Direct substitution in Bessel's equation gives the solution $\sqrt u\,J_\nu(zu^\rho)$ vanishing at zero. It has nonzero derivative there and therefore spans the solutions with that boundary condition. Its derivative at one is $\rho zJ_{\nu-1}(z)$, since $\rho\nu=1/2$. Each positive zero yields a nonzero admissible eigenfunction. The minimum thus uses the first positive zero and $b_\beta=1/\sqrt\lambda$. At $\beta=1$ the formula recovers the classical $2/\pi$. [Bessel equation](https://dlmf.nist.gov/10.2) · [Derivative formula](https://dlmf.nist.gov/10.6) · [Weighted Volterra norms and Bessel zeros](https://doi.org/10.1002/mana.200810274).

For $0<\beta<1/2$ the fixed per-index condition gives a particularly simple separation. Put $a=2^{-\beta}$. Place the late block above $(1/2+\eta)N$ as before. In the finite construction take the early ruler in $[0,(a-\eta)X]$. With a prescribed prefix take it in $[(a/2+\eta)X,(a-\eta)X]$. The same finite deletions preserve the indicated asymptotic populations since $X=o(\sqrt N)$. For all resulting early/late pairs, $d/N\ge1/2+\eta/2$ eventually, so $d^\beta\ge(1/2+\eta/2)^\beta X>x$. Letting $\eta\downarrow0$ gives the following lower bounds for $F_\beta(N)/N^{(1+\beta)/2}$:

* Finite rulers attain at least $2^{-(1+\beta)/2}-o(1)$ at all sufficiently large cutoffs.
* A residual family of perfect rulers has limsup at least $2^{-1-\beta/2}$.

This generic constant strictly exceeds $b_\beta/2$ for every $0<\beta<1/2$. Indeed the squared Hilbert–Schmidt norm of $T_\beta$ is $1/(1+\beta)$, while strict convexity gives $2^\beta<1+\beta$. Thus both the exponent of the normalized subcritical frequency and the failure of the joint-window coefficient have witnesses among single perfect rulers.

## One ruler and all exponents

For every fixed Sidon set $A$, the set of exponents $\beta\in(0,1)$ satisfying
$$
 \limsup_{N\to\infty} F_\beta(N)/N^{(1+\beta)/2}>0
$$
has Hausdorff dimension zero. In contrast, for a residual family of perfect rulers this dimension-zero set is comeager in $(0,1/2)$. In fact the lower coefficient $2^{-1-\beta/2}$ above holds for a comeager set of those exponents on each such ruler.

To see the dimension bound put $s_j=A(2^j)/2^{j/2}$. The square-window estimate gives
$$
 \sup_{K\ge1}\sum_{K\le j\le2K}s_j^2<\infty.
$$
Indeed $s_j^2\le2\int_{2^j}^{2^{j+1}}A(t)^2/t^2\,dt$ by monotonicity. Apply the [finite mean-square inequality (2)](CONTINUOUS-WINDOW-MOMENT.md) with empty distinguished set, step one, $X_0=2^K$, $Y_0=2X_0^2$ and $h=X_0$. Its right side is bounded since $A(Y_0)\le1+\sqrt{2Y_0}$. If zero is a mark, first remove it and use $(z+1)^2\le2z^2+2$ in the integral. This argument needs only a constant bound on exact quadratic windows.

Fix $0<\beta_0<1$ and restrict to $\beta\in[\beta_0,1)$. For $2^k\le u=\log_2 N<2^{k+1}$, take $m=\lceil\beta u\rceil$, $n=\lceil u\rceil+1$. Then $|\beta-m/n|\le2/n$. Each counted pair has smaller endpoint at most $N^\beta$ and larger endpoint at most $2N$. It follows that
$$
 F_\beta(N)\le A(2^m)A(2^n)\le 2^{3/2} s_m s_n N^{(1+\beta)/2}.
$$
The ranges of $m$ and $n$ lie in a bounded number, depending on $\beta_0$, of integer intervals $[K,2K]$. Thus the sum of $s_m^2s_n^2$ over all pairs of indices in these ranges is $O_{\beta_0}(1)$. For a normalized count at least $\epsilon$, there are at most $O_{\beta_0}(\epsilon^{-2})$ possible pairs. All relevant exponents in this octave are covered by as many intervals of length $O(2^{-k})$ around their ratios $m/n$.

For fixed $\epsilon>0$ the sum of these covering costs over all $k$ is finite in every positive Hausdorff dimension. Taking a countable union over positive rational $\epsilon$ and $\beta_0\downarrow0$ proves the claim. More generally, for $r\ge0$ the set where $F_\beta(N)\ge N^{(1+\beta)/2}(\log N)^{-r}$ infinitely often has dimension at most $\min(1,2r)$. The same cover has summable ordinary lengths when its threshold is $2^{-k/2}k^{1/2+\delta}$ for any $\delta>0$. Hence, for each fixed $A$ and Lebesgue-almost every $\beta\in(0,1)$, simultaneously for every $\delta>0$,
$$
 F_\beta(N)=o\!\left(\frac{N^{(1+\beta)/2}(\log\log N)^{1/2+\delta}}{\sqrt{\log N}}\right).
$$
Use the summable lengths at a smaller positive rational exponent in the logarithmic factor to obtain the displayed little-oh.

For the category assertion, the prescribed-prefix construction keeps strict margins in $x<d^\beta$. Intersect its residual conclusions over all rational exponents in $(0,1/2)$ and fix a perfect ruler in that intersection. Write $F_\beta^<(N)$ for the count with the strict inequality $a_d-d<d^\beta$. For any integers $K,l\ge1$ the exponents permitting some $N\ge K$ such that
$$
 F_\beta^<(N)/N^{(1+\beta)/2}>2^{-1-\beta/2}-1/l
$$
form an open set: the finitely many strict witness inequalities and the strict continuous numerical comparison persist on a neighborhood. This open set contains every rational in $(0,1/2)$ by construction. Intersecting the open dense sets over $K,l$ proves the stated comeager lower bound. The dimension conclusion holds for every fixed ruler independently of any category assumption.

The companion executable checks integer CRT labels, uniqueness after deletion, and the exact fast-pair comparison. Its smallest case also checks every positive integer difference of both complete constructions. The moving-cutoff upper bounds and the lower constructions received an independent mathematical read. The published Erdős discussion, Ruzsa construction, Volterra norm, and earlier fixed-slope note address ingredients or related quantifiers. This is a research proof. The search did not establish priority or an exact registered Erdős 1194 target. [Finite replay](check_near_minimal.py) · [Erdős 1194](https://www.erdosproblems.com/1194).
