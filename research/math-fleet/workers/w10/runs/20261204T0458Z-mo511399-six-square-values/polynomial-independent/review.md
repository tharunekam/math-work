# Independent review of the polynomial section classification

For fixed rational $0<|k|<1$, let $b=1+(1+k)(u+1)/(1-k)$, $t=k^2u-(1-k)^2$ and $c=1+b(t+1)$. The polynomial inputs in $\mathbb Q[u]$ making $(1+x)(1+bx)(1+cx)$ a square are $-1,0,u,t$ and three exceptional sections. At $k=-3/5$ there is also $(u-11)/16$, at $k=4/5$ there is $(9u+6)/4$, and at $k=1/2$ there is the recorded quintic. The existence of six positive integer inputs on an individual triple remains open.

## From the function field to finitely many polynomial systems

Outside the eight listed places, the three radicands are integral, their pairwise differences are units, and their product has even order. The quadratic compositum is unramified there. On its smooth projective curve, the four quotients obtained by independently changing the two signs satisfy the function-field unit equation. Riemann–Hurwitz bounds each pole height by $6D$, where $D$ is the field degree. At every place above infinity precisely one sign choice gives a pole of order $de$, because each of the two differences of squares with the first radicand has order zero. Summing gives $dD\le24D$. For a nonconstant polynomial of degree $d$, the square product has degree $3d+3$. Thus $d$ is odd and at most 23.

Assigning the five possible shared zeros of the three factors to the three pairs and imposing degree parity gives exactly the eight recorded squarefree allocations. With the notation of the original derivation, set $R_1=S_1F-G$ and $R_2=S_2F-H$. Subtract the two normalized difference-of-squares identities to obtain

$$
2F\left(\frac{\widehat B S_1R_1}{1-y}-
             \frac{\widehat C S_2R_2}{1-Zy}\right)
=\frac{\widehat B R_1^2}{1-y}-\frac{\widehat C R_2^2}{1-Zy}.
$$

The right side has order at least $2d$, and $F(0)=1$. This verifies the additional homogeneous linear constraints through order $2d-1$.

## Independent exact arithmetic

I reconstructed and factored all 88 selected determinants for odd degrees 3 through 23. The C++ program uses the recorded row indices and a separately derived recurrence for the needed series: if $S^2=P/Q$ and $S(0)=1$, then $2PQ S'=(P'Q-PQ')S$. The tail constraints come from subtracting the finite Taylor truncations from the rational full products. Every determinant uses integer arithmetic in GMP and exact Bareiss divisions.

After scaling $y=4k^2(1-k)s$, the coefficient at order $n$ of each normalized radicand lies in $4^n\mathbb Z[k]$ and has degree at most $3n$. Indeed the scaled linear factors have their linear coefficient divisible by 4, and the quadratic coefficient of the scaled $\widehat c$ is divisible by 16. The denominator of $\binom{1/2}{j}$ divides $4^j$ by the Catalan-number formula. The square-root series therefore have coefficients in $\mathbb Z[k]$. Their order-$n$ coefficients have degree at most $3n$. Multiplication, truncation and division by unit linear factors preserve this degree bound. A matrix entry for a row of order $n$ and column $i$ has degree at most $3(n-i)$ and vanishes for $i>n$.

For $|k|=1$ and $|s|=1/128$, every scaled root has magnitude at most 24. Each reversed linear factor has magnitude in $[13/16,19/16]$. The scaled quadratic is $1-Z_s s+16k^2(1-k^2)s^2$, where $|Z_s|\le24$, so it has no zero on or inside this circle. These estimates bound $|S_1|$ and $|S_2|$ by 3 and both multiplier series $\widehat B S_1/(1-\alpha s)$ and $\widehat C S_2/(1-Z_s s)$ by 8. Their order-$n$ coefficients are bounded by $3\cdot128^n$ and $8\cdot128^n$ respectively. Since $n\le45$, even the difference of the two truncated convolutions has magnitude below $2^{12}128^{n-i}$ in column $i$.

For a selected minor of size $q$, write $w=\sum n-q(q-1)/2$. On $|k|=1$ the determinant has magnitude at most $q!\,2^{12q+7w}$. Cauchy's estimate gives the same bound for each polynomial coefficient. I evaluated the determinant at $k=2^b$ with $b=3+13q+q^2+7w$. All its integer coefficients have magnitude strictly below $2^{b-1}$, so balanced radix extraction uniquely recovers them, including signs. The independent degree bound $3w$ checks the resulting polynomial. The Python verifier factors it over the rationals and reads the admissible roots from all the linear factors. Every recorded degree and candidate list agreed. The largest determinant degree was 468. The replay file records one coefficient digest for each determinant, using signed hexadecimal integers in ascending power order separated by one space.

## Surviving sections

The only admissible root is $k=1/2$ in the degree-five allocation with $A=v+5$, $B=(v-3)(v-4)$ and $C=AB$, where $v=b$. Before scaling, the two constraints on $F=(1,f_1,f_2)$ have rows $(72,18,6)$ and $(234,72,18)$. The last two columns have determinant $-108$, giving $F=(1,-1,-9)$. Its coefficient of order five in $S_1F$ yields $r=1/108$. Direct factorization of the cubic product confirms the printed square with denominator $3888^2$.

A separate affine solver uses $1+x=rA$. For $\deg B=2$ the constant coefficient of $1+vx=rB$ fixes $r$, and the remaining identities give univariate eliminants. When $B=1$, the two remaining quadratic quotients must have zero discriminant. Their resultant and their common slopes at each admissible root supply the two exceptional parameters. Direct symbolic factorizations verify all four affine sections.

The reviewed source manifest has SHA-256 e6855cafe30160e9a0ed27a024a6d04137f6c2485251c66c5f64d5fd89bf6fd3. Build minor.cpp as minor.run with a C++17 compiler, GMP C++ and GMP. Running check.py reproduces replay.json and running affine.py reproduces affine-replay.json. The result is an exact computer-assisted mathematical verification.
