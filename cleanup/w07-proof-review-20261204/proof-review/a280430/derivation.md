# Independent derivation of the A280430 generating function

R. J. Mathar's conjecture holds for every coefficient of the sequence given by the OEIS word-length formula. At OEIS index $j\ge 0$, the initial strings have length $n=j+1$. The OEIS program fixes the grouping of the radical sum, and the length-five example supplies the check $a_4=19$. [Original OEIS entry](https://oeis.org/A280430)

## From the published formula to the registered sequence

Write $K=\lfloor 2j/3\rfloor$, $t=j-1$, and $\alpha,\beta=(1\pm\sqrt 5)/2$, respectively. In the source sum for $k=0,\ldots,K$, the multiplier of $t$ is $(\alpha^k+\beta^{k+2})/(1+\beta^2)$. This sequence obeys the Fibonacci recurrence and has values $1,1$ at $k=0,1$, hence equals $F_{k+1}$. The other radical term $2(\alpha^k-\beta^k)/(\beta-\alpha)$ equals $-2F_k$. Including the constant term of the summand gives $tF_{k+1}-2F_k+2$. The identities $\sum_{k=0}^K F_{k+1}=F_{K+3}-1$ and $\sum_{k=0}^K F_k=F_{K+2}-1$, together with the initial addend $j+1$, give

$$
a_j=(j-1)F_{K+3}-2F_{K+2}+2K+6.
$$

This is the registered sequence definition. The separate source bridge proves the radical-sum equality for all indices. The earlier word-length formula comes from the OEIS entry. Deriving the maximum directly from the combinatorial rules for strings would be a separate theorem. [Canonical statement](https://github.com/lefttosolve2/open-math-agents/blob/fb72162b93fbe7a50ddbea840625c4cba123f4e7/statements/oeis-a280430.lean) · [Source bridge](https://github.com/tharunekam/math-work/blob/929088cf204ce0f233cb521f890fdaea3888e660/research/math-fleet/workers/w07/runs/20261202T003650Z/a280430/SourceBridge.lean)

## All-index calculation

Define $L(y)=1-3y+y^2$ and $H_c(y)=\sum_{m\ge0}F_{2m+c}y^m$. Since $F_{q+4}=3F_{q+2}-F_q$, multiplication by $L$ leaves only the constant and linear coefficients. Using $F_2=1,F_3=2,F_4=3,F_5=5,F_6=8$ gives

$$
H_2=1/L,\qquad H_3=(2-y)/L,\qquad H_4=(3-y)/L.
$$

For $j=3m+r$, $r\in\{0,1,2\}$, put $d=\lfloor 2r/3\rfloor$. Then $K=2m+d$. Let $G_r(y)=\sum_{m\ge0}a_{3m+r}y^m$. On coefficients, multiplication by $m$ corresponds to $y\,d/dy$. Substituting the formula for $a_j$ yields

$$
G_r=3yH'_{d+3}+(r-1)H_{d+3}-2H_{d+2}
       +\frac{4y}{(1-y)^2}+\frac{2d+6}{1-y}.
$$

For $P_r=G_r(1-y)^2L^2$, polynomial expansion gives the following ascending coefficients.

| $r$ | $d$ | Coefficients of $P_r$ |
|---|---|---|
| 0 | 0 | $2,-2,-1,12,-9,2$ |
| 1 | 0 | $4,-13,20,-6,-2,1$ |
| 2 | 1 | $7,-22,33,-16,2$ |

The full series is $A(x)=G_0(x^3)+xG_1(x^3)+x^2G_2(x^3)$. The three rows give $\sum_{r=0}^2 x^r P_r(x^3)=(1+x+x^2)N(x)$, with

$$
N(x)=2+2x+3x^2-7x^3-9x^4-6x^5+14x^6+12x^7+
7x^8-7x^9-6x^{10}-3x^{11}+x^{13}+x^{14}.
$$

The common denominator is $(1-x^3)^2 L(x^3)^2$. Cancelling $1+x+x^2$ gives

$$
D(x)=(1+x+x^2)(x-1)^2(x^6-3x^3+1)^2.
$$

Since $D(0)=1$, $A=N/D$ in the formal power series ring. Its coefficient equations are exactly the registered convolution, including all initial indices. I independently checked the polynomial expansion and all 39 listed OEIS values using exact integer and rational arithmetic.

## Lean and filing evidence

I read the entire 2,797-byte submission. Its Fibonacci addition identity proves the degree-sixteen recurrence for each of the three residue classes. Kernel computation checks indices 0 through 15. The recurrence proves every remaining coefficient. The submission references the template's placeholder theorem only to obtain its type. The accepted receipt names `OMA.solution` and lists the three axioms `propext`, `Classical.choice`, and `Quot.sound`. I used the archived checker output without running Lean again. [Reviewed proof](https://github.com/tharunekam/math-work/blob/929088cf204ce0f233cb521f890fdaea3888e660/research/math-fleet/workers/w07/runs/20261202T003650Z/a280430/proof.lean) · [Checker receipt](https://github.com/tharunekam/math-work/blob/7977951e24f0ccf4d9cb5975da04fcf812c0c87b/verification/oma-publication/receipts/oeis-a280430.json)

The worker's filing audit identified an earlier pending claim by `harryxo`, number 115476. The mathematical sign-off establishes completion of the registered proof. Priority, publication, and contributor credit depend on the separate filing record. [Worker's filing audit](https://github.com/tharunekam/math-work/blob/929088cf204ce0f233cb521f890fdaea3888e660/research/math-fleet/workers/w07/runs/20261202T003650Z/README.md)
