# The largest possible totient summand index through one million

If a positive integer $y$ satisfies $y\varphi(y)\le 10^6$, then $y\le1980$. Equality is attainable since $1980\varphi(1980)=950400$. This gives a short arithmetic proof of the cutoff used to audit every triple in the finite A262982 problem.

For an odd prime power $p^e$, its contribution to $\varphi(y)^2/y$ is $p^{e-2}(p-1)^2\ge1$. At the prime 2 its contribution is $2^{e-2}\ge1/2$. Multiplicativity gives $y\le2\varphi(y)^2$, including $y=1$. Thus $y^3\le2\cdot10^{12}<12600^3$.

If $y$ has $r$ distinct prime factors $p_1<\cdots<p_r$, then

$$
\frac{y}{\varphi(y)}=\prod_{i=1}^r\frac{p_i}{p_i-1}.
$$

Each factor decreases when its prime increases. The smallest six distinct primes have product 30030, so $y<12600$ has at most five. Substitution of the five smallest primes bounds the quotient by $77/16$. Hence $y^2\le10^6\cdot77/16<2194^2$. The smallest five primes have product 2310. This time $r\le4$ and substitution of $2,3,5,7$ bounds the quotient by $35/8$, giving $y\le2091$.

If $30\nmid y$, one of $2,3,5$ is absent. Of all products on at most four remaining primes the largest possible is attained at $2,3,7,11$, giving at most $77/20$. Consequently $y^2\le10^6\cdot77/20<1981^2$. This leaves only the multiples of 30 between 1981 and 2091. They are 2010, 2040 and 2070. Their totients are respectively 528, 512 and 528. All three products exceed one million.

The accompanying JavaScript checks these three calculations, the sharp witness and the integer inequalities. A second computation sieves Euler's totient over every positive $y\le10^6$, an independent exhaustive range because $\varphi(y)\ge1$. It finds precisely 1358 eligible values and the same maximum. The arithmetic argument and sieve are auxiliary to the stock Lean submission for the registered step.
