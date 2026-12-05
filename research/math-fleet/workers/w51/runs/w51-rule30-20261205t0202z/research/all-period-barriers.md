# What the earliest-mismatch argument forces

Write $x_t(j)$ for Rule 30 from the singleton, $c_t=x_t(0)$ and $y_t=c_t\lor x_t(1)$. Fix $p>0$ and suppose, conditionally, that $c_{t+p}=c_t$ for every $t\ge N$. No supposition is made about either neighboring column.

## The first masked disagreement has an exact date

For $T\ge N$ let $w(T)$ be the least $d\ge1$ such that $x_T(-d)\ne x_{T+p}(-d)$. This exists and satisfies $w(T)\le T+p$, since the later black left endpoint is outside the earlier row. Then

$$
\min\{h\ge0:y_{T+h}\ne y_{T+p+h}\}=w(T)-1.
$$

When $w(T)>1$, the nearest negative discrepancy moves one site toward the center in one tick. At its receiving site both other inputs agree, so the left-permutive update preserves the discrepancy. All nearer western sites still agree because they had three matching inputs, including the common center where applicable. This proves $w(T+1)=w(T)-1$ up to its arrival at site $-1$. The exact local identity $y_t=c_{t+1}\mathbin{\mathrm{xor}}x_t(-1)$ now gives the formula. At the first disagreement the center is white and both of its immediate neighbors differ across the lag. The sponsor's driven-left low-bit/parity factor theorem also yields this timing. [Driven-left complexity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30DrivenLeftComplexity.lean) · [Finite masked Jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30FiniteMaskedJen.lean)

In particular each interval $[S,2S+p)$, $S\ge N$, contains a white-time masked discrepancy. Taking $S_j=2^j(N+p)-p$, there are at least $m$ distinct ones in $[N,S_m)$ for every $m\ge1$. Their presence supplies no contradiction while the eastern half can keep emitting discrepancies.

## A nonlinear countermodel with the same white gate

Rule 210 updates by

$$
F_{210}(L,C,R)=L\mathbin{\mathrm{xor}}((1-C)R)=F_{30}(L,C,R)\mathbin{\mathrm{xor}}C.
$$

Both rules are left-permutive. For each fixed center, the output depends on the right input exactly when the center is white. Their right-edge moving-frame maps have the same triangular form, in which the bit at depth $d$ is XORed with a function of strictly smaller depths. Both maps consequently have a triangular inverse, preserve first-difference depth, and return every prefix through depth $d$ in $2^d$ steps. In both dynamics, starting from the singleton, the two endpoints remain black at positions $-t,t$. [Wolfram Atlas, rule 210](https://atlas.wolfram.com/01/01/210/)

In Rule 90 the singleton row at age $t$ is supported on sites of parity $t$. This follows by induction from the update $L\mathbin{\mathrm{xor}}R$. Thus an occupied site never has an occupied immediate neighbor. On exactly these rows $(1-C)R=R$, so the entire Rule 210 singleton orbit equals the Rule 90 singleton orbit. Reflection symmetry keeps the two neighbors of the center equal. It follows that the center is white at every positive age and that the nearest west and east lag discrepancies have equal radii at every pair of distinct ages. The extreme endpoints certify that both radii exist. [Rule 90](https://mathworld.wolfram.com/Rule90.html)

In this example the white-time corrections occur only logarithmically often. Put $a(t)=x_t(1)$. Writing the Rule 90 row as the Laurent polynomial $(z+z^{-1})^t$ over the field of two elements gives $x_{2n}(2j)=x_n(j)$ and $x_{2n}(2j+1)=0$. Consequently $a(2n)=0$, $a(1)=1$, and for $n\ge1$,
$$
a(2n+1)=x_n(0)\mathbin{\mathrm{xor}}x_n(1)=a(n).
$$
A positive age has $a(t)=1$ exactly when its binary expansion consists entirely of ones. For lag one and $t\ge1$ the masked signal differs at $t,t+1$ precisely when $t=2^k-1$ or $t=2^k-2$ for some positive $k$. These times have unbounded gaps and counting function of order $\log t$.

This proves a barrier for arguments based only on the shared structural properties. It even preserves the quadratic term in the Boolean polynomial for the update. At a black center Rule 30 returns $1-L$, while Rule 210 returns $L$; the two singleton configurations already differ after one tick. Rule 30's permanently black cell immediately inside its left edge is one example of additional information that distinguishes the dynamics. There is also a short distinction for this particular clock: under a permanently white Rule 30 center, site 1 obeys $e(t+1)=e(t)\lor x_t(2)$, so its trace is nondecreasing and eventually constant. Finite masked Jen excludes that behavior. Rule 210 lacks this monotonicity. The example supplies no counterexample for Rule 30 or for any argument using its white-run monotonicity.

## No fixed excess after the sampled period

Let $K,q\ge1$ and fix any lower bound $N_0$ for starting ages. Color the ages $N_0+qj$ by the length-$K$ center word starting there. Some color occurs infinitely often. Fix one occurrence $N$ and take an arbitrarily late occurrence $N+p$. Then $q$ divides $p$, and the length-$(p+K)$ center word at $N$ has period $p$: equality at offset $p$ holds for the $K$ required positions. The repeated sample of length $p$ therefore agrees with the true clock at every elapsed time $0,\ldots,p+K-1$. This argument also handles $p<K$ because the overlapping equal words enforce exactly the same period relations.

For these $N,p$, the verified finite-prefix theorem makes every positive dyadic test at depth $d\in[N,N+p+K-1]$ white. Thus a cutoff $N+p+C$ with absolute $C$ cannot always find a black probe. For any fixed $K$ the same chosen onset works for infinitely many lags divisible by $q$. It may depend on $K$. For a finite version, two of the first $2^K+1$ aligned starts have a common color.

## A genuine Rule 30 barrier at every bounded western depth

Fix $K\ge2$. Prescribe the true singleton center through age $K$ and a permanently black center from age $K+1$. The exact realization theorem supplies a unique configuration with that center trace and an empty initial positive half. By finite inverse locality its initial row agrees with the singleton at every site $j\ge-K$. In particular, it has the same right edge and the same irreducible right-edge signature as the singleton. [Rule 30 realization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4ccbd62691332643e485fcc55dbe79f15dde3252/lean/Ruliology/CellularAutomata/Rule30Realization.lean)

At ages $t\ge K+1$ its entire western half is forced. Site 0 is black, site $-1$ is white by the first west inverse step, and successive sites alternate under the same inverse step at every such age. Consequently infinitely many western sites are black already at age $K+1$. A configuration bounded on the left initially stays bounded on the left at every finite age, so this particular completion was unbounded on the left from the outset. It satisfies any prescribed finite number of genuine seed-prefix tests. The sponsor's perturbation theorem proves a related construction with an eventually white trace. A proof for the true singleton must use the *full* western vacuum or an invariant that forces a finite witness depending on the proposed clock.

The independent period-six clock/mask case and its sharp geometric deadline are documented in [the 84-site ring derivation](../gap8/README.md). That result uses an explicitly periodic physical mask. To apply that argument to an arbitrary periodic center one would still need to control the masked response at its white phases.
