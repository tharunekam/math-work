# Campbell’s sixth-input cutoff

I checked `literature/campbell-sixth/free-sixth-theorem.md` at SHA-256 `da39c06050675821706b5bc4d31f8cdd0699a2b6d4a46b054146412d16a7270e`. Its large-input conclusion holds including the threshold itself. The scope is the displayed Campbell double-contact model in its original six input coordinates.

Let $A=5+\sum x_i$ and $T\ge\max(256A,\lceil(4096A^4)^{1/3}\rceil)$. At any $s\in[-1,0]$ set $u=T-s$, $y_i=x_i-s$, and $B=\sum y_i$. Then $u\ge T$, $y_i\ge1$, $B\le A$, $B/u\le1/256$, and $u^{3/2}\ge64B^2$. All six factors in $G(s)=(T-s)\prod y_i$ are strictly positive. In particular its positive square root $Y$ is differentiable on an open neighborhood of the entire interval.

For the Laurent expansion at positive infinity, translation by $s$ changes the polynomial part to $S(s+X)$ and leaves the coefficient $e$ of $X^{-1}$ unchanged. The coefficients of degrees 2, 3 and 4 in $\sqrt{1-uz}\prod_i\sqrt{1-y_i z}$ thus give $S'(s), S(s), e$, respectively. For degree $j>0$ in the five-factor product the absolute value is at most $B^j/2$. Each monomial contains a nonconstant square-root-series coefficient of magnitude at most $1/2$, and the multinomial expansion of $B^j$ dominates the sum of the monomials. Convolving with the first factor gives exactly the three error bounds in the manuscript. All of $S',S,e$ are negative. In particular

\[
eS'-S^2 > (39\cdot125-65^2)u^6/1024^2.
\]

Arithmetic–geometric mean gives $Y/u^3\le (B/(5u))^{5/2}<1/65536$. For each index $i$, $\sqrt{\prod_j y_j}/y_i\le(B/4)^2$ by applying the same inequality to the other four distances and using $y_i\ge1$. Logarithmic differentiation then gives $|Y'|/u^2\le 5B^2/(32u^{3/2})+Y/(2u^3)<1/256$.

The equation for a root is $(s-\rho)(S(s)\pm Y)=-e$. When $e\ne0$, it gives two possible functions $s+e/(S(s)\pm Y)$. Neither denominator vanishes because $|S|/u^3>63/1024$. Their derivatives have the sign of $(S\pm Y)^2-e(S'\pm Y')$. In units of $u^6$, the absolute perturbation of $S^2-eS'$ is bounded by $2(65/1024)/65536+1/65536^2+(41/1024)/256$. The enclosed rational-arithmetic check verifies the remaining strictly negative margin. Both functions are strictly decreasing through both endpoints. Each contributes at most one root per fixed contact parameter, even real.

Positive, distinct integer **slopes** $a,b,c$ give three distinct roots $-1/a,-1/b,-1/c\in[-1,0)$, contradicting the bound of two. Scalar normalization of the cubic preserves its roots. If $e=0$, then $F=(X-\rho)^2(S^2-G)$ with $\deg(S^2-G)\le1$, which also excludes three distinct roots. The argument requires marks $x_i\ge1$ for the derivative estimate. Roots from an unrelated reparametrization of the input variable need their own bound.

For the remaining finitely many integer values of $T$, the separate finite-slope argument is sound. The four cubic coefficients are quadratic in $\rho$, so there is a nonzero rational annihilating hyperplane. Choose its sign so its highest nonzero elementary-symmetric coefficient is positive. Translating all three slopes by the same sufficiently large lower bound makes the constant coefficient strictly positive and every other surviving coefficient nonnegative. Thus the smallest slope is bounded. For each root $s=-1/a$ corresponding to such a smallest slope, the polynomial $F(s;\rho)$ has degree at most two and takes value $e^2\ne0$ at $\rho=s$. This also covers the possibility $S(s)\pm Y=0$ in the bounded regime. The resulting cubic determines its other roots.

This audit checks the cutoff and the fixed-sextuple finiteness argument. The archived quintet enumeration was not rerun.

## Public record checked December 5, 2026

Dujella’s MathOverflow question still gives Sadowski’s five-input family in its latest displayed substantive edit. No answer containing a six-input example appears. Dujella’s dated December 3 problem list still poses Problem 1.5 and records examples with five. A recent search using the exact problem wording and authors found no subsequent primary report giving six. These checks establish what the reviewed public sources report.

[MathOverflow question](https://mathoverflow.net/questions/511399/how-often-can-an1bn1cn1-be-a-square) · [Dujella, Problem 1.5](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf)
