# Complete classification through six prime factors of m

Under n=3m this range is the part divisible by 3 of the classical equation 2φ(n)=n+1 with at most seven primes in n. Lehmer and Wong classified that range. These computations independently reproduce it. [References](../20261205T1626Z-classical-support/classical-Lehmer-comparison.md)

The positive integers $m$ satisfying $4\varphi(m)=3m+1$ and having at most six distinct prime factors are exactly

$$
1,\quad 5,\quad 85,\quad 21{,}845,\quad 27{,}874{,}645,\quad
1{,}431{,}655{,}765,\quad 2{,}330{,}987{,}557{,}377{,}365.
$$

**There is no solution with exactly six prime factors.** The count applies to the factors of $m$ for arbitrary prime support of $3m+1$. An intermediate product of the prime factors of $m$ can have any positive defect allowed by the search bounds.

| Number of prime factors of $m$ | Solutions, in factored form |
|---:|---|
| 0 | $1$ |
| 1 | $5$ |
| 2 | $5\cdot17$ |
| 3 | $5\cdot17\cdot257$ |
| 4 | $5\cdot17\cdot257\cdot65537$ and $5\cdot17\cdot353\cdot929$ |
| 5 | $5\cdot17\cdot353\cdot929\cdot83623937$ |
| 6 | None |

## Bounds for the next prime

Every solution is squarefree. Indeed $\gcd(m,4\varphi(m))=\gcd(m,3m+1)=1$, while $p^2\mid m$ would imply $p\mid\varphi(m)$ by the prime-power formula.

Write the factors of a prospective solution in increasing order. Suppose the product of the initial factors is $d$, with $t$ factors $p_1<\cdots<p_t$ left. Put $P=\prod_i p_i$, $A=4\varphi(d)$ and $k=A-3d$. Totient multiplicativity gives

$$
k=A\left(1-\prod_{i=1}^t(1-1/p_i)\right)+\frac{1}{P}>0.
$$

The empty prefix has $d=1$ and $A=4$. After appending $p=p_1$, the new defect is $kp-A$ and must again be positive. Thus $p>A/k$. For $t\ge2$, the elementary inequality $1-\prod_i(1-x_i)\le\sum_i x_i$ for $0\le x_i\le1$ gives

$$
kp\le A\sum_i p/p_i + p/P \le tA + p/P < tA+1.
$$

As $kp$ and $tA$ are integers, $p\le tA/k$. At each step the checker tries every prime in this finite interval that exceeds the last chosen prime. For a single prime $m$, the equation is $4(m-1)=3m+1$, giving $m=5$. The empty product $m=1$ also satisfies the equation.

## Completing the last pair

Write $q<r$ for the last two primes. The equation to solve is $A(q-1)(r-1)=(A-k)qr+1$, equivalently

$$
(kq-A)r=A(q-1)+1,\qquad
(kq-A)(kr-A)=A^2-Ak+k=:K .
$$

Both factors of $K$ are positive, since $kq>A$ and $r>q$. When the interval for $q$ has at most 256 integers, exact division in the first equation produces all integral possibilities. For a longer interval the checker uses a complete prime factorization of $K$. For each positive divisor pair $uv=K$, $u<v$, it tests whether $q=(A+u)/k$ and $r=(A+v)/k$ are integers and whether $q$ lies in the required interval. This exhausts the two-prime completions. The choice of 256 affects only the cost.

| Target size | Prefixes with two factors left | Direct intervals | Intervals using divisors | Integral pairs | Prime pairs |
|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 0 | 1 | 1 |
| 3 | 3 | 3 | 0 | 1 | 1 |
| 4 | 16 | 16 | 0 | 2 | 2 |
| 5 | 242 | 167 | 75 | 3 | 1 |
| 6 | 38,328 | 5,556 | 32,772 | 10 | 0 |

For target size six, the successive prefix counts are 1, 7, 34, 393 and 38,328. The last step scans 579,394 integers in the direct intervals and factors 32,772 distinct values of $K$ in the wider intervals. The accompanying transcript gives each of the ten surviving integral pairs and a proper divisor of one member.

## Reproducing the integer proof

Run the following command from the directory containing the files, using Python 3.9 or later and GNU coreutils. The complete output is recorded in `six-factors-of-m-stdout.txt`.

~~~sh
python3 -I six-factors-of-m.py
~~~

GNU `factor` supplies candidate factors in batches. The Python checker multiplies each factorization back to the input and proves the primality of its factors. Primes up to one million are tested by trial division through the integer square root. For each larger proposed prime $n$, the checker recursively obtains the full factorization of $n-1$ and verifies a generator $g$ modulo $n$. It checks $g^{n-1}=1\bmod n$ and $g^{(n-1)/s}\ne1\bmod n$ for every prime $s\mid n-1$. These checks exhibit a unit of exact order $n-1$. Thus there are $n-1$ distinct units modulo $n$, proving $n$ prime. An incomplete factorization or failed primality claim stops the checker.

Across all sizes, the run verifies 95,486 complete factorizations and 85,223 distinct proposed primes, including 62,612 large primes by generator certificates. The checker also evaluates the original totient equation on every reported solution. Any additional solution must contain **at least seven distinct primes**.
