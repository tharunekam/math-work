# Retaining the denominator in the uniform clique-trace bound

For $k\ge3$, set $t=\lfloor k/25\rfloor$, $D=R(k,k)-1$, and $A=\binom{k}{t}\binom{k+t}{t}$. The stronger numerical statement sufficient for the graph argument is
\[
(t+1)(k+A)\le 2D.
\]
For $k<25$ this follows from $A=1$ and $R(k,k)\ge k$. For $25\le k<450$, the accompanying integer table checks 18 intervals. Each uses the largest binomial cost in its interval and the smallest Erdős first-moment power. All 18 margins are positive.

For $k=25t+s$ with $t\ge18$, the matched binomial tilts yield $A24^{k-t}\le26^{k+t}$. The strengthened exponential certificate is
\[
8(t+1)^2 26^{52t+2s}\le 2^{25t+s}24^{48t+2s}.
\]
Check the base $t=18$. The induction uses $4(t+2)\le5(t+1)$ and $25\cdot26^{52}\le16\cdot2^{25}24^{48}$ to pay for the next quadratic factor. The remaining $s$ steps use $26^2\le2\cdot24^2$. Squaring the tilted inequality and canceling the denominator shows $(t+1)A\le 2^{\lfloor(k-2)/2\rfloor}$. The polynomial term $(t+1)k\le k^2$ obeys the same upper bound for all $k\ge20$.

Let $I$ be a maximum red clique in the red neighborhood $S$ of a vertex of a $(k+1,k+1)$-avoider. If $|I|\ge t$, the trace estimate gives
\[
(t+1)|S| \le (t+1)(k+A)+|I|D \le (|I|+2)D \le 25(t+1)D.
\]
The last step uses $|I|<k$ and $k+1\le25(t+1)$. If $|I|<t$, the off-diagonal Ramsey bound directly gives $|S|\le A$, which also suffices. The same reasoning holds for the opposite color. A uniform degree cap of $25D$ in both colors yields the proposed bound $24R_{k+1}\le625R_k$ at all positive indices; $k=1,2$ follow from $R_2\le2$ and $R_3\le6$. The graph statement is a research refinement of the classical bounded vertex-deletion ratio result. The registered limit remains open.
