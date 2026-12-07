# Eighth-power estimate from the last truncated prime block

Let $B=2^{2^m}$ be the least dyadic sieve boundary above the required size, $A=2^{2^{m-1}}$, and $x>2^{2048}$. Thus $B=A^2$, $x\le B\le(2x)^2$ and $A\ge2^{2048}$. Equality $B^3=(2x)^5$ belongs to the first case.

If $B^3\le(2x)^5$, use the ninth-power sieve ranks unchanged. In its modulus bound cap the square from block 1 by $B$, using the actual square-root endpoint. The two leading block factors, the parity factor and the single extra prime give $D^{24}\le 2^{24}x^{72}B^{67}$. Cubing and applying the case inequality gives $D^{72}\le 2^{407}x^{551}$.

If $B^3>(2x)^5$, the prime mass of the outermost block is at most $3/10$. It is zero if $x\le A$. Otherwise $A^6>x^5$, so $\log x/\log A<6/5$. Abel summation over the actual interval $(A,x]$ gives $S\le\log 4(\log(\log x/\log A)+1/\log A)$. The elementary inequality $\log(6/5)\le1/5$ gives $S\le\log4/5+2/2048<3/10$. Use rank zero only at index zero. Its upper truncation is one, and its relative deficit is exactly $S$. This fits the previous outer error allowance $(49/50)^3/(6(99/200))$. The fourth-order and inner blocks are unchanged. The omitted square improves the modulus to $D^{24}\le2^{110}x^{158}$, which implies the same common 72nd-power bound.

Both cases retain at least $q/512$ of the model density, with $q^3\ge1/(108x)$. For $H=2^{17}x^8$,

$$
(Hq/512)^{72}\ge 2^{576}x^{552}/108^{24}>2^{407}x^{551}\ge D^{72}.
$$

The strict survivor inequality applies. The fifteenth-power bound for $x\le2^{512}$ contributes a uniform constant $2^{3599}$. The tenth-power bound for $2^{512}<x\le2^{2048}$ contributes $2^{4110}$. Thus the mathematical bound is $Y(x)\le2^{4110}x^8$ for every $x\ge2$. The full eighth-power Lean composition is pending.
