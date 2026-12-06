# One free row among eight rows with a fixed phase at 10,080

Put $T=10080$ and $D=\prod_{i=1}^9(1-X^i)$. Normalize the nine input constants to one and use multiplicities starting at zero. The flat output coefficient $C_n$ is zero at even partition parity and is a sign at odd partition parity. The parity block over $\mathbf F_2$ is $K=(1+X^T)/D$, of degree $T-45$ and weight 4,860. Its periodic extension is $p$.

**Theorem.** Fix eight signed rows, each periodic or antiperiodic under the weighted shift $T$ from its first coefficient. If the remaining row has weight $3\le k\le9$ and some choice of that row gives a flat product, there is a flat product with the same eight rows and the same first $T/k$ exceptional signs in which the exceptional row also has a fixed phase under $T$. The new output has period dividing $2T$.

## Finite linear calculation

For a nonempty $E\subseteq\{2,\ldots,9\}$, let $S$ be a binary polynomial supported in $\mathrm{supp}(K)$ and require $[X^n]DS=0$ whenever $n$ is divisible by no member of $E$. The matrix has the 4,860 columns $X^jD$ for $j\in\mathrm{supp}(K)$, restricted to those rows from $0$ to $T$. For singleton weights 3 through 9 its rank is 4,859, giving $S=0$ or $K$ because $DK=1+X^T$. The nullity for weight 2 is 161. Direct column elimination and an independent 45-bit recurrence-state calculation agree on all 255 nonempty sets.

The 69 nonempty sets of nullity one have these maximal members: $\{4,5,6,8\}$, $\{4,5,7,8\}$, $\{3,5,6,9\}$, $\{3,6,7,9\}$, $\{5,6,7,9\}$, $\{4,5,8,9\}$, $\{3,6,8,9\}$, $\{5,6,8,9\}$, $\{5,7,8,9\}$, and $\{4,6,7,8,9\}$.

## Shift equations

Let $B_i(X^i)$ place a bit one at each negative sign on row $i$. Expanding the product modulo four gives

$$
DC=1-2\sum_{i=1}^9(1-X^i)B_i(X^i)\pmod4.
$$

For a multiple $h$ of $T$, define $\sigma_n=(C_n+C_{n+h})/2\bmod2$. This is supported on $p$. In any row with fixed phase under $h$, the two shifted sign bits sum modulo two to a constant on the weight's progression. Its $(1-X^i)$ difference vanishes away from zero. Thus $D\sigma$ is supported on multiples of exceptional weights, apart from any transient. When the phases start at zero, shifting past $D$ at $1\le n<45$ uses only zero coefficients among $C_{h-1},\ldots,C_{h-44}$, so positive-degree equations hold from the start. Degree zero is a multiple of each exceptional weight.

Every aligned $T$-block of $\sigma$ has degree at most $T-45$. After multiplication by $D$, neighboring blocks overlap only at a multiple of $T$. Thus for nullity-one sets the finite calculation implies $\sigma_{jT+r}=b_jp_r$ for bits $b_j$. Eventual input phases likewise give this relation on all sufficiently late blocks.

Take $h=T$ and one exceptional row. Let $\delta_m$ be the XOR of its sign bits at raw indices $m,m+T/k$. At positive degrees we have $D\sigma=(1-X^k)\delta(X^k)$ over $\mathbf F_2$. Its left side vanishes except at block boundaries, where it equals $b_j+b_{j-1}$. Therefore $\delta_m$ is constant on each raw $T/k$-block, equal to $b_j+c$ for a single fixed bit $c$.

## Geometric replacement

The output blocks have the form $E_jU(X)$ and the exceptional row blocks have the form $A_jV(X^k)$ for fixed first blocks $U,V$ and signs $E_0=A_0=1$. The output signs agree across a shift exactly when $b_j=1$ on odd-parity positions. The exceptional signs disagree exactly when $b_j+c=1$. Hence $(E_{j+1}/E_j)/(A_{j+1}/A_j)$ is a fixed sign $\eta$ and $E_j=\eta^j A_j$.

Write $Y=X^T$, $A(Y)=\sum_{j\ge0}A_jY^j$, and let $P(X)$ be the product of the eight fixed row numerators. Their denominator is $J(Y)=(1-Y)^u(1+Y)^{8-u}$. The exact integer series identity gives

$$
P(X)V(X^k)=U(X)N(Y),\qquad N(Y)=J(Y)A(\eta Y)/A(Y).
$$

Since $\deg U<T$ and $U(0)=1$, the residue-zero subsequence of the polynomial on the left equals $N(Y)$. Hence $N$ is an integer polynomial with constant one. For $\eta=1$ the equation is independent of $A$ and we may take $A=1/(1-Y)$. For $\eta=-1$, the identity $N(Y)N(-Y)=(1-Y^2)^8$ forces $N(Y)=(1-Y)^a(1+Y)^{8-a}$ with $0\le a\le8$. Comparing linear coefficients in $N/J=A(-Y)/A(Y)$ gives $a-u=A_1=\pm1$. Thus $A(Y)/(1+A_1Y)$ is even and equals $B(Y^2)$, with $B_j=A_{2j}$ and $A_{2j+1}=A_1A_{2j}$. Taking $B=1/(1-Y^2)$ gives the geometric signs $A_j=A_1^j$ and preserves the same eight rows, first exceptional block, first output block and rational identity. Both new series have a fixed phase under shift $T$.
