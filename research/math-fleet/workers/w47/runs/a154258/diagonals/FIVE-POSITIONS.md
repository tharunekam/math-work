# Five consecutive samples of a Fibonacci shift

Let $F_0=0$, $F_1=1$ and $F_{n+2}=F_{n+1}+F_n$. For arbitrary nonnegative integers $s,t,h$, put

$$H_k=F_{s+hk}+F_{t+6k}^2.$$

**Theorem.** For every prime $q\ge5$, the five numbers $H_0,H_1,H_2,H_3,H_4$ occupy at least two classes modulo $q$. Consequently $\gcd(H_1-H_0,H_2-H_1,H_3-H_2,H_4-H_3)$ is positive and has no prime divisor other than 2 and 3. At $h=12$ the same conclusion holds already for three consecutive samples. Any starting point $k_0\ge0$ can be absorbed into $s,t$.

The stride in the linear index can be arbitrary. Taking $h=6a$ fixes both indices modulo 6, so a pair admissible for A154258 at $k=0$ remains admissible for every $k$. Five is optimal even with this restriction. For $q=5$, $s=11$, $t=6$, $h=6$, the successive residues are $3,3,3,3,0$.

## Proof for primes above 5

In the splitting field of $x^2-x-1$ over $\mathbf F_q$, write $D^2=5$, $\alpha=(1+D)/2$ and $\beta=(1-D)/2=-\alpha^{-1}$. Both roots are units and distinct. Binet's identities follow from the recurrence and initial values. They give $DF_m=\alpha^m-\beta^m$, $L_m=\alpha^m+\beta^m$, and $5F_m^2=L_{2m}-2(-1)^m$. For a proposed constant value $r$ of $H_k$, consider

$$
\begin{aligned}
5(H_k-r)={}&D\alpha^s(\alpha^h)^k-D\beta^s(\beta^h)^k\\
&+\alpha^{2t}(\alpha^{12})^k+\alpha^{-2t}(\alpha^{-12})^k-2(-1)^t-5r.
\end{aligned}
$$

Group terms with equal bases. At most five distinct bases remain. If this expression vanishes for $k=0,1,2,3,4$, every grouped coefficient is zero. Indeed the first $m$ equations for $m$ distinct bases give a Vandermonde determinant equal to a product of nonzero differences.

The bases $b=\alpha^{12}$ and $b^{-1}=\alpha^{-12}$ are distinct, since their difference is $DF_{12}=144D\ne0$. Neither is 1. Their respective square-term coefficients $\alpha^{2t},\alpha^{-2t}$ are nonzero and have product 1. Neither constant terms nor the other square term can cancel either coefficient. The two linear-term bases must therefore match $b,b^{-1}$, one apiece. This covers all possible collisions. If the linear bases coincide, hit 1, or miss either square base, at least one uncancelled square coefficient remains.

Vanishing of both grouped coefficients now forces the product of the two linear-term coefficients to be 1. Their actual product is $-D^2(\alpha\beta)^s=-5(-1)^s$. Thus $q$ divides either 6 or 4, a contradiction.

For $h=12$, the linear bases already equal $b,b^{-1}$ because $\beta^{12}=\alpha^{-12}$. There are at most three distinct bases including 1. The same Vandermonde argument requires only three samples.

## The ramified prime 5

The recurrence gives $F_n=n3^{n-1}\pmod5$ for $n\ge0$, interpreting $3^{-1}$ in the field for $n=0$. The right-hand side has the prescribed initial values and satisfies the recurrence since 3 is the double root of $x^2-x-1$ in $\mathbf F_5$.

Set $\rho=3^h$. For a proposed constant $r$, the difference $H_k-r$ is $Q(k)+\rho^k B(k)$, where

$$
Q(k)=3^{2(t-1)}(t+6k)^2-r,\qquad B(k)=3^{s-1}(s+hk).
$$

Here $3^{12}=1$ in the field, $Q$ has degree exactly 2, and $B$ is at most affine. Let $E$ advance the index $k$ by one. Applying $(E-\rho)^2$ annihilates $\rho^kB(k)$. Five consecutive zeros of $H_k-r$ give three consecutive zeros of $(E-\rho)^2 Q(k)$. If $\rho\ne1$, this is a quadratic with nonzero leading coefficient $(1-\rho)^2\operatorname{lc}(Q)$. It cannot vanish at $0,1,2$ in $\mathbf F_5$. If $\rho=1$, this is the nonzero constant $2\operatorname{lc}(Q)$. In the latter case three consecutive zeros of $H_k-r$ were already impossible. This applies in particular to $h=12$.

## Other even strides in the square index

More generally put $H_k=F_{s+hk}+F_{t+bk}^2$ for an even nonnegative integer $b$. If a prime $q\ge5$ covers five consecutive samples, then $q\mid F_{2b}$. At $b=0$ this condition always holds because every prime divides $F_0=0$, including when all five shifts are equal as integers. For $b>0$ and $q>5$, replace the two square-term bases above by $\alpha^{2b}$ and $\alpha^{-2b}$. Their difference is $DF_{2b}$. When it is nonzero, they are distinct, neither equals 1, and the same coefficient-product contradiction applies. For $q=5$, the formula $F_n=n3^{n-1}$ shows $5\nmid F_{2b}$ precisely when $5\nmid b$. Since $b$ is even, $3^{2b}=1$. The square term on the sampled line is the quadratic $3^{2(t-1)}(t+bk)^2$ with nonzero leading coefficient, so the same finite-difference proof applies. Taking $b=6$ leaves $F_{12}=144$ as the only possible source of primes in the bound.

## Consequences for counterexample constructions

In Pan's proof for a prime plus two powers of two, one prime divisor of a Fermat number applies along an entire strip $v_2(b-a)=j$. This depends on factoring $2^a+2^b=2^a(1+2^{b-a})$. For the mixed Fibonacci shifts above, a prime $q\ge5$ cannot cover even five consecutive samples on an admissible affine line with square-index step six, for **any** chosen target residue. This rules out assigning one such prime to a whole strip containing this line. Different primes can still cover different samples. Mixed-prime coverings and isolated counterexamples remain open. [H. Pan, Acta Arith. 148 (2011), 55–61](https://doi.org/10.4064/aa148-1-4)

Rui-Jing Wang's Theorem 1.1 gives an explicit class $N\bmod M$ avoiding both $p+F_s$ and $p+L_t$. Yang Gao's Theorem 1.2 gives a class $n_0\bmod M$ avoiding $p+F_{2^k}+F_q$ for prime $q$. In each of their displayed classes, Euclid's algorithm gives $\gcd(N-10,M)=1$, using the corresponding initial term in place of $N$. Since $10=F_2+F_4^2$, Dirichlet's theorem gives arbitrarily large A154258 representations in each of those exact progressions. [Wang, arXiv:2506.12047, Theorem 1.1](https://arxiv.org/html/2506.12047v1) · [Gao, AIMS Mathematics 11 (2026), 36517–36538](https://doi.org/10.3934/math.20261412)

The initial terms themselves have A154258 witnesses. In Gao's Section 4.1 progression, $n_0-10=155398989363933186474726425105344056488153156377$ is prime, giving $(s,t)=(2,4)$. For Wang's Theorem 1.1 initial term, $N-8010$ is prime and $8010=89+89^2=F_{11}+F_{11}^2$. Each of the two supplied primality certificates has 26 recursively verified nodes. The Gao certificate uses trial division and complete factorizations of prime predecessors. The Wang certificate also uses twelve elliptic curve nodes. Its affine point has order a previously certified prime $r>(m^{1/4}+1)^2$ modulo the candidate $m$. The verifier checks nonsingularity, point membership, every required unit denominator, and annihilation by $r$. If $m$ were composite, reduction at a prime divisor at most $\sqrt m$ would contradict Hasse's bound. The source publications supply the initial terms and the excluded forms. These A154258 witnesses and their certificates are independent computations. [Wang, Theorem 1.1](https://arxiv.org/html/2506.12047v1) · [Gao, Section 4.1](https://doi.org/10.3934/math.20261412) · [MIT 18.783, elliptic primality certificates](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec_s_11.pdf)

The 2025 classification for $p+F_s$ gives two exceptional classes modulo the minimum modulus 312018. Translating those classes by Fibonacci squares excludes at most eight square indices in a complete 144-index period for any fixed target class. There are 96 odd-Fibonacci indices in that period. This counts exactly what those two published exceptional classes certify. Other reasons for nonrepresentability may apply to individual integers. [Arithmetic Progressions not Containing Numbers of the Form $p+F_n$](https://doi.org/10.1080/00150517.2025.2475883)

The accompanying Python checks use only integer arithmetic. From this directory run `python3 check_diagonals.py`, `python3 check_progressions.py`, `python3 verify_prime.py gao` and `python3 verify_prime.py wang`. The diagonal tests cover 274,625 stride-six cases, 4,225 slope-two cases, and 203,125 variable-stride cases with even $0\le b\le24$. The last group includes 15,625 zero-stride cases and 11,625 cases with fixed admissible index residues. The finite tests illustrate the general proof above. This note has no Lean kernel receipt.
