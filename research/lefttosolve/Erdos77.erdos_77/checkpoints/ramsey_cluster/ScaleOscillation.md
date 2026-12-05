# Why one-step regularity still allows two different growth rates

The exact Ramsey results above use the fact that $\log R(n,n)$ is nondecreasing. Even a uniform upper and lower bound on every successive multiplicative increment of an increasing integer sequence leaves room for persistent oscillations on separated scales.

For $n\ge1$, set $e_1=1$. For every power $q=4^k$, prescribe $e_{n+1}-e_n=2$ for $q\le n<2q$ and $e_{n+1}-e_n=1$ for $2q\le n<4q$. These intervals partition the positive integers. Put $A_n=2^{e_n}$. Every quotient $A_{n+1}/A_n$ is either $2$ or $4$.

The first part of the block raises $e_n$ by $2q$. The second part also raises it by $2q$. Consequently $e_{4q}=e_q+4q$. Starting with $q=1$ gives the exact formulas

$$
 e_q=\frac{4q-1}{3},\qquad
 e_{2q}=\frac{10q-1}{3}.
$$

Along $n=q$, the normalized logarithm $e_n/n$ tends to $4/3$. Along $n=2q$, it tends to $5/3$. Inside the first part of each block $e_n/n$ increases, since $e_n=2n-(2q+1)/3$. Inside the second part it decreases, since $e_n=n+(4q-1)/3$. Thus the limit inferior and superior of $A_n^{1/n}$ are $2^{4/3}$ and $2^{5/3}$. The cluster-interval theorem fills the interval between them.

The same oscillation occurs in square-index samples. The indices $4^k$ are squares. For $n=2\cdot4^k$, take $m=\lfloor \sqrt n\rfloor^2$. Then $n-m=O(\sqrt n)$. The increment bound gives $|e_n-e_m|\le 2(n-m)$, hence $e_m/m-e_n/n\to0$.

This is an auxiliary integer sequence. Its relevance to the Ramsey problem is the list of insufficient hypotheses: monotonicity, two-sided exponential bounds, bounded ratios at consecutive integers, and vanishing one-step changes of the normalized rate all hold in this example. An argument excluding these alternating scale intervals for actual Ramsey numbers must use further graph information.
