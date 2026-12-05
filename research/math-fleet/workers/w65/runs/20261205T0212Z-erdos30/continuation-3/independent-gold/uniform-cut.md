# Relative phases for which every common cut loses linearly many marks

In the notation of `endpoint-loss.md`, a positive fraction of the relative phases $a$ give an obstruction **for every common phase $b$**. For all sufficiently large $q=2^e$ with $e$ odd, at least $1/300$ of the relative phases have the following property. Every Sidon ruler in $[0,4(q+2)^2-1]$ supported on the two residue pools $(b+D)\cup(b+a+5D)$ has at most $2q-q/800000$ marks, uniformly in $b$. Window assignments, the selection of marks, and repeated lifts are allowed.

Take $M=576$. Partition the representatives of $2^{-1}\{t:C(t)=3\}$ into $M$ equal-size bins up to rounding. As in the endpoint argument, same-bin pairs give distinct $(a,r)$, $0<r\le L=\lceil V/M\rceil$, requiring eight ordered differences in residue $r$. After excluding the base-field subgroup there are at least $(1/(72M)-o(1))V^2$ such pairs. Write $B_0(a)$ for their count at a fixed $a$. Its mean over $a$ is at least $(1/(72M)-o(1))V$; it does not depend on $b$.

For any interval $I$ of $L$ consecutive residues, any translate $A$ of either Bose pool satisfies

$$
|A\cap I|=\frac{q L}{V}+O(\sqrt{q}\log V)
$$

uniformly in the two sets. Indeed, with unnormalized Fourier coefficients the relative-difference identity gives $|\widehat{A}(k)|^2=q-\widehat{1_H}(k)\le q$ for every nontrivial character. The geometric sum for the interval satisfies $|\widehat{1_I}(k)|\le 1/|\sin(\pi k/V)|$ and the sum of this bound over $1\le k<V$ is $O(V\log V)$. Fourier inversion gives the estimate. In the two end intervals $[0,L-1]$ and $[V-L,V-1]$, the combined two pools therefore have at most $2q/M+O(\sqrt{q}\log V)$ representatives each, uniformly over all phases.

If an ordinary difference $r-V$ with $0<r\le L$ occurs between representatives, its smaller endpoint must lie in the first interval and its larger endpoint in the second. The number of such residues is bounded by the product of the two endpoint counts. It is thus at most $(4/M^2+o(1))V$ for every $a,b$, with the same error bound for all of them. Set

$$
B_*(a)=\max\{0,B_0(a)-K_q\},
$$

where $K_q$ is the maximum of that endpoint-count product over all $a,b$. Every common cut $b$ has at least $B_*(a)$ charged residues. The mean of $B_*$ is at least $(1/82944-o(1))V$, since $1/(72M)-4/M^2=1/82944$. Also $B_*\le L$. For large $q$, at least $1/300$ of the phases $a$ therefore satisfy $B_*(a)\ge V/200000$: otherwise its mean would be at most $V/200000+(V/576+1)/300$, strictly below the lower bound.

For every such $a$ and every $b$, at least $V/[200000(2q-1)]\ge q/400000$ typed labels must be omitted in the first $4V$ sites. There are at most three extra copies, and at most $1+\sqrt{32q+40}$ marks in the final strip of the square target. These terms are eventually at most $q/800000$, which proves the bound. This restricts relative phases independently of the choice of common cut. Relative phases outside the certified family and four unrelated choices of phase remain available.
