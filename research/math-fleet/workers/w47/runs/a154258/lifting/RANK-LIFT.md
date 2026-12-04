# Fibonacci ranks and modular covers for A154258

Write $F_s$ for the Fibonacci number, with $F_0=0$ and $F_1=1$. A modular covering disproof would choose a residue $n$ and finitely many primes such that every parity-admissible shift $F_s+F_t^2$ leaves a residual divisible by one of those primes. The following lemmas restrict this strategy. The one-parameter constructions use $t=2$, so $F_t^2=1$ and the required odd Fibonacci value is present. The contiguous-prime certificates at the end allow $t$ to vary in the initial witness and then preserve it.

## Three choices suffice to remove one prime

Fix a prime $q$ and a positive stride $L$ such that $q$ does not divide $F_L$. For every $a$ and every forbidden value $c$ the list $F_a,F_{a+L},F_{a+2L}$ contains a value different from $c$ modulo $q$. Indeed
$$F_a F_{a+2L}-F_{a+L}^2=(-1)^{a+1}F_L^2.$$
If the three values were equal, the left side would vanish but the right side would be nonzero. The identity follows from the addition rule and $F_a F_{a+L+1}-F_{a+1}F_{a+L}=(-1)^{a+1}F_L$, whose induction in $a$ changes the sign at each step.

For a collection of earlier primes take $L$ to be a common multiple of 6 and all their Pisano periods. Replacing $a$ by $a+jL$ with $0\le j\le2$ preserves both the index class modulo 6 and every earlier residual modulo its prime. Choose $c=n-F_t^2\pmod q$ to avoid the next prime. In particular a minimal modular cover requires $q\mid F_L$ for each of its primes when $L$ is computed from the other primes. For a cover containing $p=2$, first restrict to the parity-admissible shifts leaving an odd residual, then discard the vacuous prime 2.

## An infinite family with no finite covering obstruction

Choose distinct prime integers $\ell_i\ge5$ and one prime $q_i$ dividing each $F_{\ell_i}$. All $q_i$ are odd, since $F_k$ is even precisely when $3\mid k$. Strong divisibility $\gcd(F_v,F_w)=F_{\gcd(v,w)}$ shows $q_i\mid F_v$ precisely when $\ell_i\mid v$. The period modulo $q_i$ divides $4\ell_i$: the companion matrix $Q=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$ raised to $\ell_i$ is scalar modulo $q_i$, and its determinant gives that scalar's fourth power as one.

Start with index $a=2$ for odd desired inputs or $a=3$ for even desired inputs. Apply the three-choice lemma in succession, starting with $L=6$ and multiplying $L$ by $4\ell_i$ at each step. Each fresh rank $\ell_i$ is prime to the preceding stride. For every integer $r$ there is a single admissible shift $u=F_s+1$ with $r-u$ coprime to $2\prod q_i$, provided $r$ has the desired parity. Dirichlet's theorem on primes in arithmetic progressions yields infinitely many actual representations $p+u\equiv r\pmod{2\prod q_i}$. No bound on the finite family's cardinality is required. Choosing a prime in this residue class can increase the represented integer, so this argument leaves individual target integers open.

## Simultaneous avoidance for 28,628 primes

At fixed index parity, a forbidden value $F_s=c\pmod q$ occurs at most twice among distinct Fibonacci states in a single Pisano period. With $b=F_{s+1}$, Cassini gives
$$b^2-cb-c^2=(-1)^s.$$
For a fixed right-hand side there are at most two choices for $b$ in the prime field. The pair $(c,b)$ determines the index modulo the Pisano period because advancement and reversal of the Fibonacci state are bijections.

Let $L$ be even and sample $s=a+kL$. For prime $q$ whose Pisano period is $T_q$, this state orbit has exactly $d_q=T_q/\gcd(L,T_q)$ states. At most $2/d_q$ of the $k$ in a full cycle hit a specified value modulo $q$. For finitely many $q$, sample $k$ modulo the least common multiple of their $d_q$. The union bound proves simultaneous avoidance whenever $\sum_q 2/d_q<1$, even if the periods share factors.

The included standard-library Python verifier takes $L=6$ and all 28,628 primes in $[1{,}000{,}000,1{,}400{,}000]$. It sieves the primes exactly, checks candidate periods by fast doubling, and tests minimality by removing each prime factor. It rounds every summand **upward** to a multiple of $10^{-9}$. The resulting sum is at most $746256561/10^9$, leaving over a quarter of the positions in each chosen cycle. With $a=2$ for odd $r$ and $a=3$ for even $r$, the admissible residual $r-F_s-1$ is odd. The preceding Dirichlet argument therefore gives infinitely many actual representations in every class modulo twice the product of this prime interval. The verifier covers that interval only. It places no lower bound on the least prime divisor of a general counterexample.

Run `python3 period_sieve.py` to regenerate `sieve-result.json`. The Pisano-period interval calculation and its application of Dirichlet are mathematical and computational evidence separate from the Lean helper proofs.

## Extending w09's contiguous small-prime obstruction

For odd input residues, the simultaneous lift extends the earlier w09 threshold from 101 to 103. Let $C$ be all odd primes at most 101 except 79, and let $L=4{,}035{,}011{,}349{,}600$, the least common multiple of 6 and their periods. W09 proved that for every sufficiently large odd input one of its fixed shifts avoids all primes through 101. Given any odd residue $r$, first choose such a large input congruent to $r$ modulo $2\prod_{p\in C}p$. Its w09 indices $s,t$ then avoid every prime in $C$ for the residue $r$.

Now vary $s$ through $s+kL$ for $0\le k<13$ while keeping $t$ fixed. The periods for 79 and 103 are 78 and 208, respectively. In each case the orbit length at stride $L$ is 13. At most two indices are forbidden by 79 and at most two by 103. At least nine of the thirteen resulting shifts therefore avoid every prime through 103. These shifts may be much larger than those in w09. This is a uniform obstruction to a periodic cover through 103; it does not preserve w09's numerical lower threshold for positive residuals.

[W09 finite-shift certificate and earlier thresholds](https://github.com/tharunekam/math-work/blob/e16cb19ca2c4cf241dded82254f59f9b2b4185a0/research/math-fleet/workers/w09/runs/20261203T2217Z-a154258/sun-modular/REPORT.md)

## Both parities and every prime through 199

The combined period and finite-pair certificate shows that for every residue $r$ modulo $2\prod_{3\leq p\leq199}p$ (product over primes) there exists a parity-admissible Fibonacci shift $u$ with $r-u$ coprime to that modulus. Hence every such residue class contains infinitely many represented integers. It also rules out a covering disproof of the whole conjecture using any subset of primes through 199.

For each step of the certificate, let $S$ denote the primes still under consideration and $D$ a proposed group to omit. Compute $L=\operatorname{lcm}(6,T_p:p\in S\setminus D)$. If the sum of $2\gcd(T_p,L)/T_p$ over $p\in D$ is less than one, any index pair avoiding the remaining primes can be lifted to avoid all primes in $S$. Keep $t$ fixed and vary $s$ by multiples of $L$. This changes neither the input parity condition nor any residue test in $S\setminus D$. The simultaneous avoidance proof applies to the forbidden value $r-F_t^2$ at each omitted prime. Repeated removal leaves 20 core primes.

For each parity there are 1,024 admissible ordered pairs with $2\le s,t\le49$ and odd prospective residual. The verifier assigns an arbitrary forbidden residue modulo each core prime. At each node it bounds how many currently surviving pairs each remaining prime could eliminate by the cardinality of its most populous residue class. If their sum is smaller than the number of surviving pairs, the remaining primes cannot cover them. Otherwise it branches on every feasible residue of the prime with largest capacity. It also discards children when the unchanged upper bounds from the other primes already prove failure. This is exhaustive over arbitrary, independently chosen forbidden residues, including every choice induced by one integer $r$. In the core step the forbidden residue is $r$ and the tested quantity is $F_s+F_t^2$.

The Python verifier closed the even search in 7,068 nodes and the odd search in 4,849 nodes. Restoring all omitted groups proves the full contiguous-prime assertion. The two finite searches were also replayed using a separate C++ bit-mask implementation. Run `python3 contiguous_cover.py` alongside `period_sieve.py` to rebuild `contiguous-result.json`, including the complete prime groups and rational costs. The two-variable core makes this assertion independent of w09's finite-shift calculations.
