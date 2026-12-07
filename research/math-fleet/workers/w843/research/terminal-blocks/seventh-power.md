# Seventh-power estimate using three terminal scales

Use the ninth-power partition and its cubic wheel density $q^3\ge1/(108x)$. For $x>2^{2048}$ let $B=2^{2^m}$ and $A=\sqrt B$. The three cases below are disjoint, including the two scale equalities.

| Terminal scale | Even truncation orders | Integral modulus estimate |
|---|---|---|
| $B^{10}\le(2x)^{13}$ | Original $2,2,2,4,4,\ldots$ | $D^{240}\le2^{1111}x^{1591}$ |
| $B^{10}>(2x)^{13}$ and $B^3\le(2x)^5$ | $0,2,4,4,4,\ldots$ | $D^{72}\le2^{467}x^{467}$ |
| $B^3>(2x)^5$ | $0,2,2,4,4,\ldots$ | $D^{24}\le2^{110}x^{158}$ |

In the first case the square from block one is at most $B$, the square from block zero is at most $x^2$, and the remaining factors contribute at most $B^{43/24}$. Thus $D\le2x^3B^{67/24}$. Raising to the power 240 yields the first estimate.

In the middle case, the discarded square from block zero saves $x^2$. Increasing the rank at index two adds $B^{2/4}$. Consequently $D\le2xB^{79/24}$. Cubing the 24th power uses $B^3\le(2x)^5$ and gives $2^{72+395}x^{72+395}$.

If $x\le A$, the last block has no primes. Otherwise its mass $S$ is bounded by $\log4\bigl(\log(\log x/\log A)+1/\log A\bigr)$. The middle case gives $\log x/\log A<20/13$. The integer inequality $13\cdot263^{16}>20\cdot256^{16}$ implies $\log(20/13)<16\log(263/256)\le7/16$. Since $A\ge2^{2048}$, this gives $S\le(\log4)(7/16)+2/2048<61/100$. The rank-zero deficit is exactly $S$. The increased rank-four block has deficit at most $(49/50)^5/40$. Their sum is below twice the original cubic allowance, preserving the total $511/512$ budget.

In the third case the outer mass is below $3/10$, as in the eighth-power argument. The omitted outer square alone suffices.

Put $H=2^{18}x^7$. For each modulus power $r=240,72,24$ the cubic density estimate gives a lower bound for $(Hq/512)^r$ with respective powers of $x$ equal to $1600,480,160$. The prefactors strictly dominate $2^{1111},2^{467},2^{110}$ as verified by exact integer arithmetic. Thus the survivor bound applies in each case.

For $2\le x\le2^{512}$ the fifteenth-power estimate contributes a constant $2^{4111}$ after reducing the exponent to seven. For $2^{512}<x\le2^{2048}$ the tenth-power estimate contributes $2^{6158}$. Consequently $Y(x)\le2^{6158}x^7$ for all $x\ge2$. The full Lean statement remains under construction.
