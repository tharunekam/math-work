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

The companion executable checks integer CRT labels, uniqueness after deletion, and the exact fast-pair comparison. Its smallest case also checks every positive integer difference of both complete constructions. The moving-cutoff upper bounds and the lower constructions received an independent mathematical read. The published Erdős discussion, Ruzsa construction, Volterra norm, and earlier fixed-slope note address ingredients or related quantifiers. This is a research proof. The search did not establish priority or an exact registered Erdős 1194 target. [Finite replay](check_near_minimal.py) · [Erdős 1194](https://www.erdosproblems.com/1194).
