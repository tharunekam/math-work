# Dyadic periods, western edge bits and backward edge profiles

Let $H=2^k$, $x_t(j)$ be the singleton row, $c_t=x_t(0)$ and $d_k$ be the first black depth to the left of its right edge at age $H$. We use the conventions and existing period results in [the moving-edge note](moving-edge-diagonal.md).

## A carry constraint that needs no near-return hypothesis

For $1\le j<H$ put $r=H-j$. Define $S(k,j)$ as the XOR of the genuine high-band coefficients $\operatorname{band}(k,2H-j,v)$ over the nonzero binary submasks $v$ of $H-j$. The same-age identity yields
$$
S(k,j)=c_{2H-j}\mathbin{\mathrm{xor}}D_j(H),\qquad D_j(t)=x_t(-t+j).
$$
The explicit western edge theorem gives $D_j$ period $2^j$ from time $2^j-1$. Hence for **every** $1\le j\le k$, $D_j(2^k)=D_j(2^j)=:\delta_j$. These constants can be computed at their fixed earlier ages independent of the sampled center. [SameAgeLucasCarry](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30SameAgeLucasCarry.lean) · [FiniteDiagonals, explicit onset contributed by Troy Lowry with OpenAI Codex](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30FiniteDiagonals.lean)

Suppose the center has eventual period $P=2^v$ and let $w(a)$ be its value on the residue $a$ after onset. For all sufficiently large $k$, simultaneously for $1\le j\le k$,
$$
S(k,j)=w(-j\bmod P)\mathbin{\mathrm{xor}}\delta_j.
$$
Thus successive rows of this carry array must agree throughout their overlapping indices. A disagreement at arbitrarily late row pairs excludes every dyadic period. For two indices $j,j'$ congruent modulo $P$, the difference of the two carries on a single sufficiently late row must be $\delta_j\mathbin{\mathrm{xor}}\delta_{j'}$. For example, $\delta_1=1$ and $\delta_3=0$. In fact $D_1(t)=1$ for $t\ge1$, $D_2(t)=0$ for $t\ge2$, and the left-diagonal recurrence makes $D_3$ toggle from $D_3(2)=0$. Consequently a period-two candidate forces opposite carry parities at $j=1,3$ on every sufficiently late dyadic row. This predicts the coefficients an independent calculation must produce. It does not assert an observed disagreement with that prediction.

There is an exact tradeoff with the one-coefficient positive-offset test. With $h$ set bits a number below $2^k$ is at most $2^k-2^{k-h}$, attained by setting its $h$ highest bits. Therefore $j=H-r\ge2^{k-h}$. An entry within the strip $j\le k$, where the explicit western stabilization above applies uniformly, has at least $k-\lfloor\log_2 k\rfloor$ set bits in $r$ and at least $2^k/k-1$ nonzero submasks. Taking $r$ to be a power of two puts $j$ at least $H/2$. Thus this uniform edge estimate cannot by itself supply the western bit of the single-coefficient test at large scales.

## An exact past-row witness for small powers of two

Let $Y_s=F^{-s}(1)$ denote the unique inverse moving-edge code of the singleton. At any depth $n<d_k$, the entire prefix through $n$ repeats with period dividing $H$. For $s\le H$ with $H-s<d_k$ this gives
$$
c_{H-s}=\operatorname{bit}_{H-s}(Y_s).
$$
Indeed, at depth $H-s$, timestamps $H-s$ and $-s$ are congruent modulo the finite prefix period, and the triangular map on that prefix is a permutation. The negative row is obtained by an independent, spatially left-to-right scan. Given output bits $y_j$, its input satisfies $a_j=y_j\mathbin{\mathrm{xor}}(a_{j-1}\lor a_{j-2})$ with two missing digits white.

The following are exact infinite codes, written least significant bit first:
$$
Y_7=(111000)^\infty,\qquad Y_{15}=1(110000101010)^\infty.
$$
The script `check_dyadic_ancestors.py` derives all fifteen successive preimages from the singleton. For each step it verifies the forward rule across the whole preperiod and one full common period after both input lags have entered their cycles. This verifies infinite spatial profiles, rather than truncating them at a sample width.

For every $k\ge4$, $H$ is congruent to 4 modulo 12 for even $k$ and 8 modulo 12 for odd $k$. At bits $H-7$ and $H-15$ of the two known codes the respective pairs are $(0,1)$ and $(1,0)$. Consequently the **actual** singleton satisfies
$$
d_k>H-7\quad\Longrightarrow\quad c_{H-7}\ne c_{H-15}.
$$
The condition is sufficient for both sampled depths to lie strictly before the first nonreturning depth. Any eventual period dividing eight forces $d_k\le 2^k-7$ at every sufficiently late $k$. Infinitely many violations of that depth bound would settle the three dyadic cases 2, 4 and 8. The present analysis gives no such infinite sequence.

More generally every $Y_s$, $s\ge2$, has an ultimately periodic spatial tail whose period divides $3\cdot2^{s-2}$. Here $Y_1$ is all black and $Y_2=(100)^\infty$. For an inverse scan, a pair of consecutive input symbols $0,1$ maps the four possible two-bit memory states into at most two: after 0 the possible states are 00, 01 and 11, and after 1 they are 01 and 10. Any nonconstant periodic input has such a pair cyclically. Sample just after it each period; the recurrent memory states lie on a cycle of length at most two. The resulting tail period divides twice the input period. The preimage of a nonconstant spatial tail remains nonconstant, since the moving-edge forward rule maps either constant tail to a white tail. This proves the bound by induction. Thus for any fixed inverse age $s$, the sufficiently deep bit at $2^k-s$ ultimately depends only on the parity of $k$. Extending the explicit mismatch to every dyadic period would require additional control of the two resulting sequences as functions of $s$, as well as a genuine lower bound on the return depths.

The same calculation gives unconditional disagreements in the singleton. Set the physical observation site to $H-y$. If $16\le y\le d_k+6$, then at ages $H-7$ and $H-15$ the depths are $y-7$ and $y-15$. Both are within the returning prefix, and the latter is at least one, inside the stated periodic part of $Y_{15}$. Reading the two explicit periodic words gives a disagreement exactly when $y\bmod12\notin\{2,6,11\}$. Thus nine of each twelve successive sites in this interval separate the actual ages. Its width $d_k-9$ tends to infinity because $d_k\ge k+1$. For instance $y=16$ gives a difference at $H-16$ for all sufficiently large $k$. Setting the physical observation site to zero requires the additional depth condition.

There is an interior version for **every** lag $P>0$. Compare ages $H-1$ and $H-1-P$. The earlier inverse profile $Y_{P+1}$ has a nonconstant spatially periodic tail with period dividing $3\cdot2^{P-1}$, whereas $Y_1$ is identically black. For every sufficiently large $y$ with $y-1<d_k$, the two physical values at site $H-y$ are respectively 1 and the $(y-1-P)$th bit of $Y_{P+1}$. Every full block of $3\cdot2^{P-1}$ such sites contains at least one disagreement. As $d_k$ grows this supplies arbitrarily wide interior strips, with both compared positions strictly inside the two cones. This verifies that the lag signal exists throughout an expanding strip of physical sites, without establishing that any particular fixed site, in particular the center, is reached.
