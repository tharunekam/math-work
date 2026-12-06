# A binary restriction on the larger moving order

Let $k,j$ count the ordinary and exceptional moving marks on a nonconstant positive collision ray. Set $K=\min(k+1,j+3)$ and $Q=\max(k+1,j+3)$. The [endpoint theorem](LogarithmicVelocityRank.md) makes $K=2^A$, and the [moving-count bounds](FiveImpossible.md) give $A\ge4$. The two orders are distinct. The following obstruction does not use the velocities, fixed bases, height, or offset multiplicities.

**A set of larger terminal orders $Q$ of natural density $85/256$ is impossible.** For any fixed lower bound $A\ge a\ge4$, the density excluded by this one test is
\[
                      \frac{1-4^{-a}}3.
\]
In particular, if the difference between the two terminal orders is a power of two at least four, that difference must equal the smaller terminal order. The result concerns eligible moving counts in an unbounded family. It does not classify individual finite numerical equalities or prove that the complementary terminal orders occur.

### The test

Write $F(n)$ for the odd part of $n!$, including $F(0)=1$. The [coupled base congruence](SevenImpossible.md) comes from the equality
\[
      F(k)W_{k+1}(C)=F(j+2)W_{j+3}(B).
\]
Every fixed weight is even; $W_d$ is $1\bmod 2^{1+\nu_2(d)}$. For an even $Q$ put $s=\nu_2(Q)$ and $h=1+\min(s,a)$. Necessarily
\[
                        F(Q-1)=F(2^a-1)\pmod {2^h}.
\]
Indeed $F(2^{L+1}-1)/F(2^L-1)$ is the product of odd numbers below $2^{L+1}$. For $h\ge3$ the product of all units modulo $2^h$ is 1: inverse pairs cancel, and the four self-inverse units have product 1. The product of the odds below a multiple of 8 is also 1 modulo 4. Thus the right residue has stabilized for all $A\ge a$ at the precision used here. An odd $Q$ imposes no condition in this test.

There is a direct modulo-four description. If $b_i$ are the binary digits of $n$ and $r(n)$ is its number of nonempty runs of ones, multiplication of all odd factors gives
\[
                F(n)\equiv(-1)^{r(n)+b_0+b_1}\pmod4.
\]
In fact $F(n)/F(\lfloor n/2\rfloor)$ has sign $(-1)^{\lfloor(n+1)/4\rfloor}$. Iterating, its sign exponent modulo 2 is $\sum_i b_{i+2}+\sum_i b_i b_{i+1}$. The latter adjacent-pair count is $\sum_i b_i-r(n)$, which gives the formula.

Write $Q=2^s q$ with $q$ odd. Since $F(2^a-1)=3\bmod4$, the binary run count of $(q-1)/2$ must be **odd if $s=1$ and even if $s\ge2$**. For example, when $s\ge2$ all $q=2^d+1$ with $d\ge1$ fail. If $Q=2^A+2^d$ with $A,d\ge2$ and $A\ne d$, its odd part has precisely this form. This proves the power-of-two gap assertion.

### Equidistribution of the factorial's odd part at a fixed trailing pattern

For each fixed $s\ge1$ and $h\ge2$, as $b$ ranges over the nonnegative integers,
\[
                 F(2^s(2b+1)-1)\bmod 2^h
\]
is uniformly distributed among the $2^{h-1}$ odd residues. Here is an elementary proof.

Let $L=\max(h,3)$ and $U(n)=\prod_{1\le i\le n,\ i\ {\rm odd}}i\bmod2^h$. This is periodic modulo $2^L$. Recursing on the even factors expresses $F(n)$ as $\prod_{\ell\ge0}U(\lfloor n/2^\ell\rfloor)$. Each factor therefore depends on just $L$ consecutive binary digits. A pattern $w$ inserted into a block of zeros with at least $L$ zero guard digits on both sides multiplies the product by the constant $H(w)=F(2^L w)\bmod2^h$, independently of the other digits and of the block's position above the fixed low bits. Disjoint guarded insertions multiply their contributions.

The two patterns representing the integers 1 and 5 give $H(1)=3\bmod4$ and $H(5)=5\bmod8$ at the corresponding precisions. These follow already at $L=3$ by evaluating $F(8)$ and $F(40)$; further binary shifts have no effect at those precisions. At $h=2$ the first generates the two units. For $h\ge3$, any residue $5\bmod8$ generates the subgroup of units $1\bmod4$, by repeated squaring and $\nu_2(g^{2^t}-1)=2+t$. Together with a residue $3\bmod4$ the two patterns generate the full unit group.

Take any nontrivial multiplicative character of that finite group. At least one of the two patterns has character value different from 1. Partition free digits of $b$ into disjoint blocks of length $2L+3$. In each block select the all-zero binary string and the string containing just that pattern and its zero guards. On a uniformly random binary block these strings occur equally often. Conditional on which blocks belong to this two-string set and on the exact values of all other blocks, the character expectation has absolute value at most $\delta^J$, with $\delta=|1+\chi(H(w))|/2<1$ and $J$ the number selected. The selected count is binomial over independent blocks, with success probability $2^{1-(2L+3)}$. Its averaged bound tends to zero as the number of free bits increases. The fixed low pattern in $2^{s+1}b+(2^s-1)$ and any fixed higher prefix do not affect the bound. Dividing an arbitrary interval $0\le b<X$ into complete aligned blocks of $2^m$ consecutive values and a remainder, with $m\to\infty$ and $2^m=o(X)$, gives vanishing of every nontrivial character average. Finite character orthogonality proves equidistribution.

For fixed $s$ the positive integers with valuation $s$ have density $2^{-s-1}$. The fraction passing the required residue within this class is $2^{-\min(s,a)}$. Summing and bounding the remaining valuations by their geometric tail gives the excluded density
\[
 \sum_{s\ge1}2^{-s-1}\bigl(1-2^{-\min(s,a)}\bigr)=(1-4^{-a})/3 .
\]
At $a=4$ this is $85/256$.

[The verifier](verify-terminal-order-digits.cjs) compares the binary run formula against 65,537 direct odd factorial parts and the window formula against 35,294 direct modular products. It checks the guard identities and generating groups through modulus 256. [The exact finite counts](terminal-order-digits-check.json) supplement the proof of the limiting density.
