# What the divisor certificates give in the complementary cases

Write \(a=v_2(n)\) for a positive unitary perfect number \(n\), and suppose \(a\equiv2\pmod4\). For every odd divisor \(d\mid a\), the quotient \(a/(2d)\) is odd. Consequently \(2^{2d}+1\mid2^a+1\mid n\). The last divisibility follows from the unitary divisor sum identity, since \(2^a+1\) is odd.

**Excluding 211.** Suppose every prime divisor of \(n\) above 53 is 1 modulo 3. The integer \(D=95\,110\,361\) divides \(2^{422}+1\), satisfies \(D\equiv2\pmod3\), and is coprime to \(53!\). Thus some prime \(q\mid D\) exceeds 53 and is 2 modulo 3. The assumption \(211\mid a\) would force \(q\mid n\), a contradiction. This applies under either choice of divisibility by 3.

**Excluding 281.** Suppose 53 is the unique odd prime whose square divides \(n\). If \(281\mid a\), the prime 3373 divides \(n\) since it divides \(2^{562}+1\). It must occur with exponent one, so \(3374=2\cdot7\cdot241\) divides the unitary divisor sum \(2n\). The prime 241 then divides \(n\) with exponent one. Its unitary divisor sum is \(242=2\cdot11^2\), which divides \(2n\). Hence \(11^2\mid n\), contradicting the uniqueness of 53. Both modular exponent checks, both successor factorizations and the primalities are independently replayable with standard Python in `verify_residual_divisors.py`.

**The contribution from the seven known simple primes.** In all eight registered cases, \(P=\{3,5,7,13,127,211,421\}\) consists of prime factors of exponent one. Their contribution to the ratio of the unitary divisor sum to \(n\) is
\[
 C=\prod_{p\in P}\left(1+\frac1p\right)=\frac{6\,946\,816}{3\,475\,355}.
\]
For every other prime divisor \(q\) of exponent one, \(C(1+1/q)<2\), since the factor from 2 also exceeds one. Thus \(q>C/(2-C)=3\,473\,408/1947>1783\). In particular, 397 and 997 are each excluded under these stronger hypotheses.

## Why a finite seed-prime sieve leaves all four complementary classes

Let \(Q\) be any finite set of odd primes to test for divisibility of \(2^a+1\), and let \(S\) be any finite set of odd primes to exclude from \(a\) outside the permitted factor 3. There are unbounded exponents meeting either condition on \(3\mid a\), either residue 2 or 6 modulo 16, and every registered valuation-only exclusion, for which the only elements of \(Q\) dividing \(2^a+1\) belong to \(\{5,13\}\).

Write \(a=2m\) with \(m\) odd. An odd prime \(q\) divides \(2^{2m}+1\) precisely when the multiplicative order of 2 modulo \(q\) is \(4d\) for an odd divisor \(d\mid m\). In one direction, that order divides \(4m\) and fails to divide \(2m\). In the other, \(2^{2d}\equiv-1\pmod q\) and \(m/d\) is odd.

Choose a prime \(r\equiv3\pmod8\) distinct from 3, outside \(S\), and outside the prime factors of every such \(d\) for \(q\in Q\). One elementary construction takes an odd \(x\) divisible by 3 and all the odd primes to avoid. Every prime factor of \(x^2+2\) is 1 or 3 modulo 8 by the supplementary quadratic reciprocity laws. Since \(x^2+2\equiv3\pmod8\), at least one is 3 modulo 8, and none divides \(x\).

Set \(m=3^b r^k\), choosing \(b\in\{0,1\}\) for the prescribed divisibility by 3. The parity of \(k\) selects either admissible residue of \(a\) modulo 16. For the finitely many test primes, \(d\mid m\) now occurs exactly when \(d\mid 3^b\). Thus the tested prime divisors agree with those of \(2^{2\cdot3^b}+1\), respectively 5 or 65. Taking \(S\) to contain all named forbidden divisors that are prime, together with 5 and 7, enforces the two remaining congruences modulo 20 and 28. The bound \(b\le1\) excludes 9. All odd prime factors of \(a\) are 3 modulo 8.

The same finite list can be used to test the other large factor in the unitary divisor sum. Write \(e=v_{53}(n)\), which is required to be divisible by 4096, and take the formal value \(e=2^v\). Choose \(v\ge12\) at least as large as \(v_2(\operatorname{ord}_q(53))\) for every \(q\in Q\) other than 53. If such an odd prime divided \(53^e+1\), the order would divide \(2e\) without dividing \(e\), forcing its 2-adic valuation to be \(v+1\). The prime 53 itself never divides \(53^e+1\). The possible tested seed primes from both large factors are therefore only 5 and possibly 13. Their simple-prime successors introduce only 3, 7 and 2, all compatible with the registered conditions.

The constructed exponents satisfy the arithmetic sieve conditions. Realization as \(v_2(n)\) for a unitary perfect \(n\) imposes further conditions. The argument therefore identifies a limitation of finite lists of seed primes without deciding a complementary registered step.

The accepted ancestor search already recognizes the unresolved state containing \(P\) and records the chains through 3391, 6781, 13567, 53887, 3301 and 8191. [Canonical search and hypotheses](https://github.com/lefttosolve2/open-math-agents/blob/18fb091c41081f8c001d07081bc44c4cf8fa84f1/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H2.R1.lean)

## Source and registration audit

At canonical commit `18fb091c41081f8c001d07081bc44c4cf8fa84f1`, the audit scanned 5,417 Erdős 1052 reduction files and 4,497 landed proof files, comprising 325,380,277 bytes. It checked the Git blob identity of every file. Its searches covered explicit divisibility and zero-remainder predicates for the valuation, literal seed exponents and the two certificates. The expression scan identifies explicit registered conditions. Mathematically equivalent statements can have other formulations.

Prior contributors used both numerical certificates. @usjpin recorded the pair \((422,95\,110\,361)\), and @fullstackzach used the same prime in `odd_index_sieve_ext`. @honggyu420 used \(3373\to241\to11\) in the local exclusion `no281` in reduction #51911. These earlier arguments establish the provenance of the arithmetic. The regional implications above describe how it applies to the present hypotheses. [@usjpin’s 422 certificate](https://github.com/lefttosolve2/open-math-agents/blob/18fb091c41081f8c001d07081bc44c4cf8fa84f1/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R1.H1.R1.lean#L93) · [@fullstackzach’s sieve](https://github.com/lefttosolve2/open-math-agents/blob/18fb091c41081f8c001d07081bc44c4cf8fa84f1/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R2.H1.R1.lean#L427) · [@honggyu420’s 281 chain](https://github.com/lefttosolve2/open-math-agents/blob/18fb091c41081f8c001d07081bc44c4cf8fa84f1/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R3.H2.R1.lean#L72-L76)

Three positive \(211\mid a\) leaves matched the regional proof. Their common prefix is `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H1.R1`. Prior filings covered all three at the live check on December 5, 2026. The `.H2.R1.H1` leaf had open PR #170732, and `.H3.R1.H1` had open PR #191212. The third leaf, `.H4.R1.H1`, had signed receipt 25679 from @julianibarz, received December 4 at 16:48:45 UTC. The scan found no positive \(281\mid a\) registered leaf with an explicit matching valuation predicate. [First pending proof](https://github.com/lefttosolve2/open-math-agents/pull/170732) · [Second pending proof](https://github.com/lefttosolve2/open-math-agents/pull/191212)

Ojus Singhal’s canonical `odd_sieve_extra` also gives \(281\nmid a\) under the hypotheses of the eight registered cases. Its proof uses the factor 7 of \(3373+1\) and the additional prime 13. The chain through 241 above removes both the residue restrictions and the assumption \(13\mid n\) from that assertion. [Canonical regional theorem](https://github.com/lefttosolve2/open-math-agents/blob/459e8eedca2318db01cc445a4a1ce4a6456638cd/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R3.lean#L326-L382)
