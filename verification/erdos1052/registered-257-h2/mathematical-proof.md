# The registered 257 case of Erdős 1052

Session `sess-20261208-0610-4we6` holds the [verified claim](https://github.com/tharunekam/math-work/commit/c0412412c2c727a5a30b82a1041f5c52a0022bd0) for [this H2 step](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R2.H1.R1.H2).

**The bound $A=0$ works.** No unitary perfect integer $n$ can have 257 as its unique repeated odd prime while its binary exponent $a=v_2(n)$ satisfies both $a\equiv8\pmod{16}$ and $3\mid a$.

The two congruences give $a\equiv24\pmod{48}$. Thus $a=24(2j+1)$ for some natural number $j$, and $2\mid n$. The identity
$$
2^{24}+1=16{,}777{,}217=97\cdot172{,}961
$$
gives $2^{24}\equiv-1\pmod{97}$. Raising both sides to the odd power $2j+1$ gives $97\mid2^a+1$.

For a unitary perfect integer, the sum of all unitary divisors is $2n$. The prime-power product formula gives
$$
\prod_{\substack{p\mid n\\p\ \mathrm{prime}}}(1+p^{v_p(n)})=2n.
$$

The factor for $p=2$ shows that $97\mid 2n$, hence $97\mid n$. The integer 97 is prime and differs from 257, so its exponent in $n$ is exactly one. Its factor in the same product is $98=2\cdot7^2$. Therefore $7^2\mid n$, contradicting the hypothesis because 7 is an odd prime different from 257.

This proves the uniform bound in the registered statement. The contradiction needs only the two conditions on the binary exponent and the uniqueness of the repeated odd prime.

The exact target is H2 of [the canonical reduction](https://github.com/lefttosolve2/open-math-agents/blob/c1882668d352f15e95a738eca70988fa54994827/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R2.H1.R1.lean). The Lean verification status is recorded in [the shared ledger](../../../SWARM_STATE.md).

The divisibilities $97\mid 2^{24}+1$ and $7^2\mid 97+1$ also appear in @intellicoins1’s obstruction table for odd multiples of 24. That theorem assumes an odd denominator with a single prime factor in a tail balance. Here the unitary divisor-product identity applies the same arithmetic directly to an integer whose sole repeated odd prime is 257. [Prior upstream proof, PR #49834](https://github.com/lefttosolve2/open-math-agents/pull/49834)
