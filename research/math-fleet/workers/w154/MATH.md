# Two exclusions for the 2-adic valuation of a unitary perfect number

Let \(n\) be a positive unitary perfect number and write \(a=v_2(n)\). Suppose \(a\equiv2\pmod4\). The following conclusions use different local conditions on the prime divisors of \(n\).

- If every prime divisor of \(n\) above 53 is 1 modulo 3, then \(83\nmid a\).
- If 397 has exponent one whenever it divides \(n\), and \(199\nmid n\), then \(11\nmid a\).

Suppose 53 is the unique odd prime whose square divides \(n\), and every prime divisor other than 2, 3, 5 and 53 is 1 modulo 3 and differs from 4 modulo 5. Then 397 is simple whenever present, and 199 is excluded because \(199\equiv4\pmod5\). Both conclusions apply, giving \(\gcd(a,913)=1\) since \(913=11\cdot83\). This covers both values of \(a\bmod16\) and both possibilities for divisibility by 8191 in the eight registered cases.

## Proof

The unitary divisor sum identity is \(\prod_{p\mid n}(1+p^{v_p(n)})=2n\). Its factor \(1+2^a\) is odd, hence divides \(n\). If an odd \(d\) divides \(a\), then \(a/(2d)\) is an odd integer because \(a\equiv2\pmod4\). The factorization of \(X^k+1\) for odd \(k\) gives \(2^{2d}+1\mid2^a+1\).

For \(d=83\), direct integer division gives

\[
2^{166}+1=46\,202\,197\,673\cdot2\,024\,494\,710\,212\,435\,282\,938\,317\,497\,679\,914\,167\,705.
\]

The first factor is 2 modulo 3, so some prime divisor \(q\) of it is 2 modulo 3. Its gcd with \(53!\) is one, which forces \(q>53\). If \(83\mid a\), this gives a prime divisor of \(n\) contradicting the stated residue condition.

For \(d=11\), we have \(2^{22}+1=397\cdot10565\), and 397 is prime. Thus \(11\mid a\) would force \(397\mid n\). Simplicity of 397 makes \(1+397=398\) a factor of the product \(2n\). The odd prime \(199\) divides 398, hence divides \(n\), a contradiction.

## Lean declarations and sources

The accompanying module exports `UnitaryValuation913.not_dvd_83`, `not_dvd_11`, `not_dvd_11_and_83` and `coprime_913`. The registered ancestor supplies `seed_dvd`, `fac_one`, `single_dvd` and `odd_dvd`. Another ancestor supplies `exists_prime_mod3`. [Unitary divisor and seed lemmas](https://github.com/lefttosolve2/open-math-agents/blob/18fb091c41081f8c001d07081bc44c4cf8fa84f1/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.lean#L86-L142) · [Prime divisor modulo 3](https://github.com/lefttosolve2/open-math-agents/blob/18fb091c41081f8c001d07081bc44c4cf8fa84f1/reductions/Erdos1052.erdos_1052.R1.H2.R1.lean#L1096)

The chain from 397 to 199 appears in @adammcarter’s theorem `e2_class_22`, for the distinct balance identity with repeated prime 5 of exponent 2. That argument supplies a precedent for the small-prime chain. The proof here uses the simplicity of 397 and exclusion of 199. [Earlier factor chain](https://github.com/lefttosolve2/open-math-agents/blob/18fb091c41081f8c001d07081bc44c4cf8fa84f1/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.lean#L8534-L8542)

Ojus Singhal’s canonical `odd_sieve_extra` proves both exclusions for all eight registered cases. His hypotheses include the unique repeated odd prime 53, the joint restrictions modulo 3 and 5, and \(13\mid n\). His proof uses \(397\to199\) and \(997\to499\). The modulus-3-only theorem above weakens these assumptions for 83. The eight case specializations carry no new regional exclusion. [Canonical theorem](https://github.com/lefttosolve2/open-math-agents/blob/459e8eedca2318db01cc445a4a1ce4a6456638cd/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R3.lean#L326-L382)

The number 46,202,197,673 and its use as a modulus-3 obstruction for divisor 83 also predate this work. @7fff-zip used it in `not_dvd_m_83` on November 29, 2026, in commit `c2969113`. That source proves primality and invokes `obs_m_mod3`. @honggyu420 applied the same number to divisor 83 in a second reduction. The scan found the literal in six of 9,914 canonical Erdős 1052 proof and reduction files at `18fb091c`. The present proof replaces that primality certificate with an existence argument and gives an explicit large-prime-only statement. Neither the integer nor its obstruction is new. [Earlier named theorem](https://github.com/lefttosolve2/open-math-agents/blob/c29691139ebfbea9a476e6e555964414d57460db/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.lean#L1379-L1383) · [Earlier direct application](https://github.com/lefttosolve2/open-math-agents/blob/18fb091c41081f8c001d07081bc44c4cf8fa84f1/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R3.H2.R1.lean#L89-L97)
