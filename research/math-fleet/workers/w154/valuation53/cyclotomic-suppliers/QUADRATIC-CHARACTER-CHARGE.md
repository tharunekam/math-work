# A quadratic-character obstruction for free odd-support components

Let $n$ be an even unitary perfect number and write $v_2(n)=2^t m$, with $m$ odd. This result concerns $t\ge1$. Write $D=m/\operatorname{rad}(m)$, with $D=1$ if $m=1$, and let $R$ be the sum of the exponents of all repeated odd primes in $n$. A component indexed by $d\mid m$ is free when its seed and its ordinary descendants carry zero repeated-prime multiplicity. Define $s=d/\operatorname{rad}(d)$, $L=2^t s$, and $X=2^L$. Put $\eta=1$ exactly when $t=1$, $3\mid m$, and both 7 and 13 are ordinary. Otherwise put $\eta=0$. [Free component and charge definitions](GENERAL-DIVISOR-BUDGET.md) · [Squarefree classification](SQUAREFREE-ODD-SUPPORT.md)

## Congruence conditions at a free odd-support index

For every free odd-support $d$ with $L\ge6$, the least Mersenne terminal $2^{L+1}-1$ is prime, so $L+1$ is prime. The next ordinary vertex $4X-3$ is also prime. The latter follows from the missing-double path bound in the large-$X$ proof, which only uses that $d$ is free and of odd support, $L$ is even, and $X\ge32$. It applies to nonsquarefree and squarefree indices alike. [Least terminal](SECOND-TERMINAL-GAP.md) · [Forced first doubling](SQUAREFREE-ODD-SUPPORT.md)

These two compulsory primes imply
$$
 L\not\equiv 2\pmod 3,\qquad L\not\equiv -1,1\pmod5 .
$$
The first two forbidden values force 3 or 5 to divide the larger integer $L+1$. For $L\equiv1\pmod5$, evenness gives $L\equiv6\pmod{10}$. Since $2^{10}\equiv1\pmod{11}$ and $2^6\equiv9\pmod{11}$, this makes $4X-3$ divisible by 11. It is larger than 11.

Write $\chi_3,\chi_5$ for the quadratic characters modulo 3 and 5 and $\epsilon=(-1)^t$. If $3\nmid s$, then $L\equiv1\pmod3$, giving $\chi_3(s)=\epsilon$. If $5\nmid s$, then $L\equiv\pm2\pmod5$, giving $\chi_5(s)=-\epsilon$. Here 2 is a quadratic nonresidue modulo both 3 and 5. In particular whenever $\gcd(s,15)=1$,
$$
 \left(\frac{s}{15}\right)=\chi_3(s)\chi_5(s)=-1 .
$$
For even $t$ the possible classes of a coprime $s$ are 7 and 13 modulo 15. For odd $t$ they are 11 and 14. The classes 1, 2, 4 and 8 are therefore forbidden for every $t\ge1$ in the stated range.

The only smaller possible $L$ are 2 and 4. In both $s=1$, so $d$ is squarefree. The classification at $X=4,16$ proves that $L=4$ has no free odd-support component and $L=2$ has exactly the possible $d=3$ exception counted by $\eta$. [Complete small cases and realizations](SQUAREFREE-ODD-SUPPORT.md)

## Divisor counts

Every component with positive charge contributes at least one to $R$, and the sum of all charges is at most $R$. At most one even-support component, including index 1, can be free. For any fixed $s>1$, at most one odd-support component can be free because its least terminal $2^{2^t s+1}-1$ would belong to each such component, while the ordinary components are disjoint. Therefore
$$
 \tau(m)\le R+1+\eta+N_t(D),
\quad N_t(D)=\#\{s\mid D:\ s>1,\ 
 (3\mid s\ \text{or}\ \chi_3(s)=\epsilon),\
 (5\mid s\ \text{or}\ \chi_5(s)=-\epsilon)\}.
$$
Even-support components contain 3 whenever free and nontrivial. If index 1 is free, its $t=1$ ordinary path also contains 3. This accounts for the single allowance for even support. [External prime powers](EXTERNAL-PRIME-POWERS.md) · [Graham descent](GENERAL-DIVISOR-BUDGET.md)

Suppose $(D,15)=1$. For any of the three characters $\chi\in\{\chi_3,\chi_5,\chi_{15}\}$, put
$$
 H_\chi(D)=\sum_{s\mid D}\chi(s)
     =\prod_{p^b\parallel D}\left(\sum_{j=0}^b\chi(p)^j\right).
$$
The exact count for fixed $t$ is
$$
 N_t(D)=\tfrac14\left(\tau(D)+\epsilon H_{\chi_3}(D)
       -\epsilon H_{\chi_5}(D)-H_{\chi_{15}}(D)\right).
$$
This counts coprime $s$ with both required signs. The divisor 1 never has these opposite signs. Ignoring the individual signs bounds $N_t(D)$ above by $(\tau(D)-H_{\chi_{15}}(D))/2$. The local factors in $H_{\chi_{15}}(D)$ are $b+1$ when the character is $+1$, and 0 or 1 when it is $-1$; all are nonnegative. In particular
$$
 \boxed{\tau(m)\le R+1+\eta+\lfloor\tau(D)/2\rfloor}\qquad ((D,15)=1).
$$
For arbitrary $D$, let $D_0$ be its largest divisor coprime to 15. Bounding the noncoprime divisors trivially gives the uniform estimate $N_t(D)\le \tau(D)-\tau(D_0)+(\tau(D_0)-H_{\chi_{15}}(D_0))/2$. The two sign conditions give sharper counts when only one of 3 and 5 divides $s$.

If every prime dividing $D$ is in $\{1,2,4,8\}\bmod 15$, all divisors have character $+1$, and hence
$$
                         R\ge \tau(m)-1-\eta.
$$
This applies at arbitrary magnitude. For fixed even $t\ge2$ it also suffices that each prime dividing $D$ be 1 or 4 modulo 5. For odd $t$ it suffices that each be 1 modulo 3. At $t=1$, the independent numerical progression bounds further restrict a free nonsquarefree index to $s>10^{11}$ and $s\equiv-1\pmod{161280}$. These statements bound repeated-prime charge. They leave the existence of further unitary perfect numbers open. [Exact progression verification](ODD-SUPPORT-PROGRESSION.md)

The adjacent `verify_squarefree_characters.js` tests the congruence sieve and both exact divisor-sum expressions independently by enumeration. The proof uses only the cited supplier lemmas and elementary quadratic characters. The congruence and divisor-count argument here is an ordinary mathematical proof.

Run the verifier with `node verify_squarefree_characters.js`. Its direct checks cover 4,094 congruences, 20,000 parity-specific divisor counts, and the unit-part half bound in each applicable case.
