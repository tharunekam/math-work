# Exact degree of the periodic border transform

Fix a dyadic period $\rho=2^r\ge2$ and one offset parameter $a$. The [all-block shell calculation](ALL-Q-INTERIOR-NEIGHBORS.md) associates a bit mask on the time offsets to the periodic pair values $b(s)$ of a removed Rule 30 border diagonal. The mask has an exact linear transform. All rings and coefficients in this note are over $\mathbb F_2$.

Let $P=1+X+X^2$ and $T=X^{-1}P$. Work in the cyclic ring $A=\mathbb F_2[X]/((1+X)^\rho)$, where $X^\rho=P^\rho=T^\rho=1$. The notation $[X^i]$ extracts the coefficient at the representative of $i\bmod\rho$. The mask is
$$M_a(b)(t)=\sum_{0\le u<\rho} b(t+u)[X^{t-a}]P^{\rho-1-u}.$$
Both arguments of $b$ and all exponents are cyclic. Substituting $s=t+u$ gives
$$M_a(b)(t)=[X^0]T^tV_a(b),\qquad V_a(b)=X^{a-1}T^{-1}B(P^{-1}),\quad B(Z)=\sum_{s<\rho}b(s)Z^s.$$

For the Newton time bit $b_i(s)=\binom{s}{i}\bmod2$, with $0\le i<\rho$, its generating polynomial is $Z^i(1+Z)^{\rho-1-i}$. This follows by summing over all binary supermasks of $i$. Consequently
$$V_a(b_i)=X^a[X(1+X)]^{\rho-1-i}.$$
Indeed $P+1=X(1+X)$, while the factors from powers of $P^{-1}$ multiply to $P^{-(\rho-1)}=P$.

Write $\Delta f(t)=f(t+1)+f(t)$. Each forward output difference multiplies its spatial state by $T+1=X^{-1}(1+X)^2$. Thus an input word of Newton degree $d$ gives an output of degree at most $\lfloor d/2\rfloor$. For $d=2h$, its $h$-th difference is identically one: the top coefficient gives the nonzero cyclic all-ones word $(1+X)^{\rho-1}$, and all lower coefficients vanish. This proves sharpness at every even degree for every offset $a$. Zero input produces zero output.

The entire triangular transform is explicit. The output coefficient at level $h$ on a single input $b_i$ vanishes when $i<2h$. When $i\ge2h$ it equals
$$\binom{\rho-1-i+2h}{(i+h+1-a)\bmod\rho}\pmod2.$$
It is the constant coefficient of $X^{a+\rho-1-i-h}(1+X)^{\rho-1-i+2h}$. Here the polynomial exponent is smaller than $\rho$, so at most one representative contributes. The even input levels $i=2h$ map to a triangular basis with unit diagonal. Hence **the possible masks for arbitrary periodic input words are exactly all words of period dividing $\rho/2$**. The map has rank and nullity $\rho/2$.

The transform also intertwines output and input differences exactly:
$$\Delta M_a(b)=M_{a-3}(\Delta^2 b).$$
Shifting the cyclic input word sends $B(Z)$ to $Z^{-1}B(Z)$, so $\Delta b$ multiplies the state by $1+P=X(1+X)$. Two input differences and an offset change by $-3$ multiply it by $X^{-1}(1+X)^2$, exactly the one-output-difference multiplier.

## Consequences on the true orbit

On two good offsets $t,t'$ in the [all-block theorem](ALL-Q-INTERIOR-NEIGHBORS.md), the total border masks agree whenever $t\equiv t'\pmod{\rho/2}$. Thus for *arbitrary* $q,q'$ the rectangular bit sum
$$c(qN+t)+c(q'N+t)+c(qN+t')+c(q'N+t')$$
equals the corresponding four strict-interior response bits. All homogeneous terms and both border phases cancel. For right-hand pairs at depth $j$ the [Newton envelope](NEWTON-ENVELOPE.md) bounds input degree by $D_{j+2}-1$, since that is the maximum binary OR of indices allowed in the two adjacent columns. The right shell mask therefore has degree at most $\lfloor(D_{j+2}-1)/2\rfloor$.

The surjectivity statement concerns arbitrary periodic input words to a single shell. It does not assert that all of them are realized by a singleton-seed Rule 30 diagonal. The center-density problem still requires an analytic bound on the strict interior. The included program checks the coefficient formula, sharp even-degree diagonal, and difference intertwining independently on every offset and every Newton basis word for all dyadic periods through 32.
