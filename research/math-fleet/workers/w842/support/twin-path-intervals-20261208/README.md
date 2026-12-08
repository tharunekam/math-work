# Erickson avoidance for every target from 64,880 onward

For every integer \(m\ge64,880\) and every integer \(c>m\), an edge-coloring of the countably infinite complete graph with exactly \(c\) colors can avoid exactly \(m\) colors on every infinite induced clique. The [earlier certificate](../pruned-gap-bridge-20261208/README.md) covers \(m\ge400,000\). Here we verify every \(64,880\le m<400,000\) using graphs with paired vertices and the balanced four-role construction.

The [near-ratio result](../independent-gap-sieve-20261208/MORE.md) handles \(c\le100m\) throughout this interval. The [triangular intervals](../balanced-low-targets/TRIANGULAR-INTERVALS.md), [mixed-slot intervals](../ratio100-mixed-intervals-20261208/README.md) and [previous triangular offsets](https://github.com/tharunekam/math-work/blob/9774c87a05b1dda36b491f89a84f861afc1aa2d3/research/math-fleet/workers/w842/paired/affine-grid/symbolic-coverage.json) leave 11,809 targets. Take one of these and \(c>100m\). Write \(T(j)=j(j-1)/2\) and choose \(k\) with \(T(k-1)\le m<T(k)\). Set \(D=T(k)-m\) and \(s=\lfloor(k-2)/(D+1)\rfloor\). The verifier checks \(s\ge3\), \(\lceil(k-1)/s\rceil\ge D+2\), and \(m-3>T(k-1)\).

## Coloring using groups of two vertices

Write \(c-1=T(L)+p\) with \(0\le p<L\). In this range \(L\ge k\). Use \(L\) groups of two finite vertices each. Give all edges within a group and all edges incident to the infinite tail a single background color. Each pair of groups has its own private color on the four cross-edges. For each edge of a simple graph \(G\) on the groups, give one of those four cross-edges a second private color. The full graph uses \(1+T(L)+|E(G)|\) colors. A subset meeting \(j\) groups \(J\) uses at least \(1+T(j)\) and at most \(1+T(j)+|E(G[J])|\) colors on its infinite induced clique. Every represented group pair contributes at least one of its private colors.

Suppose \(p\le L-\lceil L/s\rceil\). Partition the groups into \(\lceil L/s\rceil\) paths of order at most \(s\). Delete edges until exactly \(p\) remain. Every induced subgraph on \(j\) groups then has at most \(j-\lceil j/s\rceil\) edges. At \(j=k-1\) its palette has at most \(T(k)+1-\lceil(k-1)/s\rceil<m\) colors. This upper bound is nondecreasing in \(j\), so it also handles smaller selections. At \(j\ge k\), the lower bound exceeds \(m\).

## The remaining totals require fewer supports

Now \(p>L-\lceil L/s\rceil\), so \(\delta=L-p< L/s\) and \(c=T(L+1)+1-\delta\). Choose \(h\in\{2,3\}\) with \(m-h\) and \(T(k)\) of opposite parity. Let \(n\) be the first order at least \(L+1\) with \(T(n)+h\equiv c\bmod2\). Triangular parity repeats \(0,0,1,1\), so \(n\le L+3\). Write \(q=\lfloor n/4\rfloor\). The required number of supports is the nonnegative integer \(e=(T(n)+h-c)/2\). Since \(T(n)-T(L+1)\le2n-3\),
\[
 e\le n+\delta/2 \le 4q+3+(4q+2)/(2s)
 \le 4q+\lceil2q/s\rceil+4 .
\]

Use the [two-pair coloring](../balanced-low-targets/TRIANGULAR-INTERVALS.md) with \(n\) anchors, \(S=k+1\), and \(r=\lfloor(T(S)-(m-h)+1)/2\rfloor\). It suffices to have \(e\) surviving positions and no \(r\) of them enclosed by \(S\) anchors. Indeed, at most \(k-1\) anchors give fewer than \(m-h\) internal colors, \(k\) misses by parity, and \(S\) anchors have at least \(T(S)-2(r-1)>m-h\) internal colors. Palette inclusion covers every larger selection. A missing attachment color leaves the internal palette triangular. Any nonempty smaller shift is 2, and \(T(k-1)<m-2<T(k)\). The full coloring has \(T(n)-2e+h=c\) colors.

## Bounding dense sets for every role size

Each of the four roles has five slots on \(b=\lceil2q/s\rceil+38\) labels and four slots on the other \(q-b\). Independently permute the \(M=4q+b\) slots onto the common positions in each role. Let \(n_0\) be the first order with \(T(n_0)\ge100m-2\), and \(q_0=\lfloor n_0/4\rfloor\). We have \(q\ge q_0\), since \(T(n)\ge c-h\ge100m-2\). The verifier checks that \(q_0>100\) and \((s-2)q_0\ge39s\), implying \(b\le q\) at every \(q\ge q_0\).

Two positions agree in one role with probability at most \(4/(M-1)\). For the two oppositely paired edge recolorings in the cited construction the conflict probability is \((2p-p^2)^2\le4p^2\) when \(p\) is this role agreement probability. The expected conflict count is at most \(32M/(M-1)<33\).

Put \(x=17/20,\ y=q_0/(101q)\), \(B_i=(1+x)^i-1\) and \(Z_i=1+yB_i\). As in the [weighted occupancy bound](../ratio100-mixed-intervals-20261208/README.md), a fixed \(r\)-set of positions is assigned weight \(y^t\) when it occupies \(t\) labels. In each role the corresponding generating polynomial is
\[
 [1+y((1+X)^4-1)]^{q-b}[1+y((1+X)^5-1)]^b .
\]
Its degree-\(r\) coefficient is at most \(Z_4^{q-b}Z_5^b/x^r\) by positivity. Independence between the four roles and \(y^t\ge y^S\) on dense sets give an upper bound on the expected number of dense \(r\)-sets. Set \(A=4+2/s\). Rounding \(b\) up in the numerator and down in the denominator bounds that expectation by
\[
 E(q)=
 \frac{Z_4^{4(1-2/s)q}Z_5^{(8/s)q}(Z_5/Z_4)^{156}}
 {x^{4r}y^S\binom{Aq+38}{r}^3}.
\]
The power 156 is \(4\cdot39\), since \(b\le 2q/s+39\).

Extend the binomial by its falling product to real \(q\ge q_0\). The factor \(Z_5/Z_4\) decreases with \(q\). For \(w=yB_i\), the derivative of \(q\log(1+w)\) is \(\log(1+w)-w/(1+w)\le w^2/2\). Thus the numerator contributes at most \(2(yB_5)^2\) to the log derivative, and \(y^{-S}\) contributes \(S/q\). The denominator subtracts at least \(3rA/(Aq+38)\). It suffices to check
\[
 2q_0(B_5/101)^2+S < 3rAq_0/(Aq_0+38).
\]
As \(q\) increases, the left-hand term \(2q(yB_5)^2\) decreases and the right-hand term increases. It follows that \(E(q)\le E(q_0)\).

At \(q_0\), set \(z_i=1+B_i/101\), \(b_0=\lceil2q_0/s\rceil+38\). The verifier compares the upward-rounded numerator below with the exact integer denominator:
\[
 z_4^{4q_0}(z_5/z_4)^{4(b_0+1)}101^S (20/17)^{4r}
 < \binom{4q_0+\lfloor2q_0/s\rfloor+38}{r}^{\!3}.
\]
The rounded powers make the left side an upper bound for the continuous one and the integer binomial is a lower bound. Each comparison therefore proves \(E(q_0)<1\). The verifier uses integer or rational operations throughout, retaining 96-bit mantissas with all discarded bits rounded upward.

The expected number of conflicts and dense sets together is less than 34. Some sample contains at most 33 such configurations. Delete one still-present member of each remaining configuration. This leaves at least \(M-33\ge e\) positions, from which any \(e\) may be kept. Every infinite subset and every \(c>m\) is thereby covered.

Run the [integer verifier](verify.py) with Python 3 in isolated mode. It assigns every target from 64,880 through 399,999 to one of the four cases and tests both the density and monotonicity inequalities for every one of the 11,809 residual targets. The full formal registered Erickson obligation remains open.
