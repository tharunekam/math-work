# Signed-total coverage through ten billion

For any putative triple let $x=2a+1,y=2b+1,z=2c+1$, $S=x+y+z$, and take pair semisums $u=a+b+1,v=b+c+1,w=c+a+1$. Then $S=u+v+w$, the three coordinates are $S-2u,S-2v,S-2w$ in some order, and $24uvw=S^3-S-210768$. The census at [869df772](https://github.com/tharunekam/math-work/tree/869df77278f260495bf9178f3141ad66a922030d/research/math-fleet/workers/w9061577/verification/all-pair-sums-through-64) excludes every $|u|,|v|,|w|\le64$ case including zero. For $T=|S|\le124$ the identity would give $24|uvw|\le2117516<24\cdot65^3$.

Negating $S,u,v,w$ together if needed and sorting them orients the total to $T\ge125$. The product is positive. All three semisums cannot be positive, since that would give $24uvw\le(8/9)T^3<T^3-T-210768$ for $T\ge125$. The remaining sign pattern is $-a,-b,T+a+b$ for $65\le a\le b$. The maximum absolute original coordinate is $Y=T+2(a+b)$. The exact height transfer gives
$$Y\le65+\sqrt{(T+65)^2+(T^3-T+210768)/390}.$$
For $T\le185564349$ the right-hand side is at most $H=128000000000$. The complete height receipts through $H$ are at [c23c9525](https://github.com/tharunekam/math-work/tree/c23c95250b543cebf864e71581b74a63945c3959/research/math-fleet/workers/w9061577/verification/complete-height-128b). The height scan uses the largest absolute *odd coordinate*.

The next possible odd total is 185564351. For $T\le B$, $2N<T^3$, $N=210768$ and $3B<2H$, any putative solution with $Y>H$ satisfies
$$3aH(2H-3B)<B^3+N.$$
Indeed $24ab(T+a+b)\le T^3+N$ first gives $4a\le T$ via $24a^2T\le T^3+N$. Now $H\le Y+T$ and $2H-3B<2(Y-T-2a)$, and $3a(Y+T)\,2(Y-T-2a)=24ab(T+a+b)$. Thus the exact inclusive cap for the smaller negative semisum magnitude is $\lfloor(B^3+N-1)/(3H(2H-3B))\rfloor$.

The [259 signed-total scanner transcripts](https://github.com/tharunekam/math-work/blob/cb0b481b09a15a156869f0712d8911cf018ebbfa/research/math-fleet/workers/w9061577/verification/total-10-billion/receipts.jsonl) cover consecutive bands terminating at 1, 2, 4, 6, 8 and 10 billion. Their inclusive caps are 10293, 83333, 683060, 2363445, 5747126 and 11522861. Each band covers every integer from 65 through the applicable cap. The checker in this directory cross-validates the argument vector against stdout, checks exit status, recomputes each cap with integer arithmetic, verifies every endpoint and rejects a nonzero witness count.

Run `node coverage-audit.mjs` (optional first argument: an alternate receipts.jsonl). This independently audits the receipt coverage. The original scanner's mathematical and implementation correctness, the earlier 128-billion bound, and the small-pair census are separate prerequisites. The combined result excludes all $|x+y+z|\le10000000000$. A remaining solution would have all three odd coordinates of absolute value at least 10000000131, since the smallest is $T+2a$. No unbounded conclusion follows from this finite scan.
