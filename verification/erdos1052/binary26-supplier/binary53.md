# Why 53 cannot divide the binary successor

Let $n$ be a positive even unitary perfect number with $a=v_2(n)$. Suppose $53$ is its only odd prime whose square divides $n$. Then

$$
53\nmid 1+2^a,\qquad a\not\equiv26\pmod{52}.
$$

An odd prime dividing $n$ other than 53 has exponent one. The exclusion uses this condition for 3, 5, and 1613 only.

## The exponent class

The powers of 2 modulo 53 repeat after 52 steps. Within the first 52 exponents the residue $1$ occurs only at zero and $-1$ only at 26. Consequently, for every $a\ge0$,

$$
53\mid 1+2^a\quad\Longleftrightarrow\quad a\equiv26\pmod{52}.
$$

If $a=26(2k+1)$, then $1+2^{26}\mid 1+2^a$ by the odd-power factorization of $1+x^{2k+1}$. Charles R. Wall tabulated the prime factorization
$$
1+2^{26}=67{,}108{,}865=5\cdot53\cdot157\cdot1613.
$$
In particular the same binary successor is divisible by both 5 and 1613. Wall's Table 1 records the numerical factorization. The argument below applies it to the repeated-53 hypothesis. [Charles R. Wall, *On the Largest Odd Component of a Unitary Perfect Number*, Fibonacci Quarterly 25 (1987), 312–316, Table 1, p. 313](https://fq.math.ca/Scanned/25-4/wall1.pdf) · [DOI](https://doi.org/10.1080/00150517.1987.12429672)

## The unitary product

By multiplicativity on prime powers, $\sigma^*(n)=\prod_{p\mid n}(1+p^{v_p(n)})=2n$. If $53\mid1+2^a$, then 5 and 1613 divide a factor of $2n$. Both are odd and therefore divide $n$. Their exponents in $n$ are one, and the two distinct corresponding factors in $\sigma^*(n)$ are $6$ and $1614$. Each is divisible by 3, so $9\mid 2n$, hence $9\mid n$. The hypothesis that 53 is the only repeated odd prime rules this out.

This excludes every exponent $a=26u$ with $u$ odd, including those for which $53\mid u$. A proposed search for an additional prime supplying 53 in that exponent class has no instances. At every admissible exponent, the full 53-adic valuation of $2n$ must come from the factors $p+1$ of the other odd primes $p\mid n$, since both $1+2^a$ and $1+53^{v_{53}(n)}$ are coprime to 53.

## Earlier formal reductions

The canonical reductions already use both ingredients. In a branch with additional hypotheses, one proof excludes 1613 using the already forced prime 5 and then applies the exponent-26 factorization. A second reduction uses the order of 2 modulo 53 to exclude 53 when $13\nmid a$. The present note checks the binary-source exclusion independently under the single repeated-odd-prime hypothesis and records a reusable all-exponent implication. [Canonical 5 and 1613 argument](https://github.com/lefttosolve2/open-math-agents/blob/199c20b209870cb0c3ef326eb6412c9c875763af/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R3.lean#L147-L165) · [Canonical order calculation](https://github.com/lefttosolve2/open-math-agents/blob/199c20b209870cb0c3ef326eb6412c9c875763af/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H2.R1.H1.R1.lean#L116-L125)

## Formal scope

The supplementary Lean module `lemmas/Binary26Supplier.lean` contains certificates for the displayed factorization and the primality of all four entries. Its proofs lift a finite window of 52 residues to every natural exponent, characterize the order and the exponents giving residue −1, and derive the two forced divisors. The finite primality certificates use ordinary divisibility through the integer square root.

The theorem `exclude_53_of_pair_ledger` proves the final arithmetic contradiction given $9\nmid n$ and the implication taking the two binary-successor divisors to $6\cdot1614\mid2n$. The preceding unitary-product argument establishes these inputs mathematically. The companion receipt lists the exact kernel commands and the axiom dependencies for every exported theorem. This consequence resolves one possible source of 53 in the repeated-prime analysis of Erdős 1052. The conjecture as a whole remains open in this work.
