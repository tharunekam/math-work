# The ordinary generating function of OEIS A280430

Nicole Anderson's sequence records the greatest total length obtainable in a duplication process on two strings of equal initial length. The OEIS entry gives an explicit formula for these lengths. On March 6, 2022, R. J. Mathar proposed a rational generating function for the sequence. The following derivation proves his formula for every coefficient. [OEIS A280430](https://oeis.org/A280430)

**Theorem.** If $a_j$ is the term at OEIS index $j$, then $A(x)=\sum_{j\geq 0}a_jx^j=N(x)/D(x)$, where

$$
\begin{aligned}
N(x)={}&2+2x+3x^2-7x^3-9x^4-6x^5+14x^6+12x^7\\
      &+7x^8-7x^9-6x^{10}-3x^{11}+x^{13}+x^{14},\\
D(x)={}&(1+x+x^2)(x-1)^2(x^6-3x^3+1)^2.
\end{aligned}
$$

**Reduction to Fibonacci numbers.** At index $j$, each starting string has length $n=j+1$. Put $K=\lfloor 2j/3\rfloor$. Let $F_0=0$, $F_1=1$, and $F_{k+2}=F_{k+1}+F_k$. With $\alpha=(1+\sqrt 5)/2$ and $\beta=(1-\sqrt 5)/2$, the explicit formula in the entry, also recorded in Michael De Vlieger's program, is
$$
a_j=n+\sum_{k=0}^K\left((n-2)\frac{\alpha^k+\beta^{k+2}}{1+\beta^2}
    +2\frac{\alpha^k-\beta^k}{\beta-\alpha}+2\right).
$$
The first fraction obeys the Fibonacci recurrence, with values $1,1$ at $k=0,1$. Indeed $\alpha+\beta^3=1+\beta^2$ because $\alpha+\beta=1$ and $\beta^3=\beta^2+\beta$. The fraction is therefore $F_{k+1}$. Binet's formula gives $-F_k$ for the second fraction. Using $\sum_{k=0}^K F_{k+1}=F_{K+3}-1$ and $\sum_{k=0}^K F_k=F_{K+2}-1$ yields
$$
a_j=(j-1)F_{K+3}-2F_{K+2}+2K+6. \tag{1}
$$

**Denominator.** Write $b_j=(j-1)F_{K+3}-2F_{K+2}$ and $c_j=2K+6$. For $j=3m+r$ with $r\in\{0,1,2\}$, one has $K=2m+\lfloor 2r/3\rfloor$. For each fixed $r$, Binet's formula expresses $b_{3m+r}$ as a linear combination of $t^m$ and $mt^m$ for $t=\alpha^2,\beta^2$. Their series in $u$ are $1/(1-tu)$ and $tu/(1-tu)^2$. Since $\alpha^2+\beta^2=3$ and $\alpha^2\beta^2=1$, a common denominator is
$$
Q(u)=(1-\alpha^2 u)^2(1-\beta^2 u)^2=(1-3u+u^2)^2 .
$$
The corresponding numerator has degree at most three for each of these four series. Thus for every $r$ there is a polynomial $P_r$ of degree at most three such that $\sum_{m\ge 0}b_{3m+r}u^m=P_r(u)/Q(u)$.

For the remaining sequence, $c_0,c_1,c_2=6,6,8$ and $c_{j+3}-c_j=4$. Writing $C(x)=\sum_{j\ge 0} c_j x^j$ gives
$$
(1-x^3)C(x)=6+6x+8x^2+\frac{4x^3}{1-x},
\qquad
(1-x)(1-x^3)C(x)=6+2x^2-4x^3 .
$$
Consequently $(1-x)(1-x^3)Q(x^3)$ is a common denominator of $A(x)$. It equals $D(x)$ in the theorem.

**Numerator.** The degree bound on $P_r$ determines it from the first four terms of its series. For each row, formula (1) supplies the values of $b_{3m+r}$, and multiplication by $Q(u)=1-6u+11u^2-6u^3+u^4$ supplies $P_r$.

| $r$ | $b_r,b_{3+r},b_{6+r},b_{9+r}$ | $P_r(u)$ |
|---|---|---|
| 0 | $-4,4,49,230$ | $-4+28u-19u^2+4u^3$ |
| 1 | $-2,9,62,264$ | $-2+21u-14u^2+3u^3$ |
| 2 | $-1,22,121,482$ | $-1+28u-22u^2+4u^3$ |

Interlacing the three series gives $\sum_{j\ge 0}b_jx^j=\sum_{r=0}^2 x^r P_r(x^3)/Q(x^3)$. Adding $C$ and multiplying by $D$ gives
$$
D(x)A(x)
 =(1-x)(1-x^3)\sum_{r=0}^2x^rP_r(x^3)+(6+2x^2-4x^3)Q(x^3).
$$
Expansion gives exactly $N(x)$ above. Finally, $D(0)=1$, so $D$ is invertible as a formal power series. This proves the claimed quotient.
