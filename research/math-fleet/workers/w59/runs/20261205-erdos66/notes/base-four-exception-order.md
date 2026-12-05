# The order of the actual exceptional count for the base-four set

Let $S=U\cup(2U+E)$ be the set in [the construction](base-four-construction.md), where the base-four digits of $U$ lie in $\{0,1\}$ and $E$ consists of the powers of four. For $n\ge1$ put $k(n)=\lfloor\log_4 n\rfloor$ and use $k(0)=0$. Write $X(N)$ for the number of $0\le n<N$ with $r_S(n)\ne 2(k(n)+1)$.

For every $m\ge3$,

$$
2\binom{m-1}{2}3^{m-3}\ \le\ X(4^m)\ \le\ (1+m^2)3^m.
$$

For the lower bound, choose an $m$-digit word $z$ with leading digit 0 or 1, exactly two digits equal to 3 at positions $a,b<m-1$, and remaining digits in $\{0,1,2\}$. Positions start at zero on the right. Then $n=2z<4^m$, and these choices give distinct integers $n$. The number of choices is the left side of the bound.

The word $w=z-2\cdot4^a-2\cdot4^b$ has only digits in $\{0,1,2\}$ and its digits in positions $a,b$ equal one. Split its digits as $w=u+v$, with $u,v\in U$, assigning the one at $a$ to $u$ and the one at $b$ to $v$. This makes both $u$ and $v$ positive. The equality

$$
n=(2u+4^{a+1})+(2v+4^{b+1})
$$

gives two distinct ordered representations entirely inside $(2U+E)\setminus U$. Indeed the unique decomposition in $U\oplus2U$ identifies $4^{a+1}$ and $4^{b+1}$ as the respective $U$-coordinates. Their distinctness separates the two summands, and their positive $2U$-coordinates exclude membership in $U$.

Also $n\notin E+E$. If an even $n$ were a sum of two powers of four, then either both powers would equal 1, or both exponents would be positive. In the latter case $n/2$ would have two digits equal to 2 when the exponents differ, and a single digit equal to 1 when they agree. None of these words has two digits equal to 3. Thus the two orientations of the mixed representations from the construction are disjoint at $n$, giving $2(k(n)+1)$ ordered mixed pairs, in addition to the two ordered pairs just constructed.

The upper bound is the count of possible self-sum rows in the construction. Since $X(N)$ is increasing and successive powers of four have fixed ratio, the two bounds imply

$$
X(N)=\Theta\!\left(N^{\log_4 3}(\log N)^2\right).
$$

The finite verifier [check_base_four.py](check_base_four.py) tests every row of the lower-bound family through $4^9$ using integer convolution.
