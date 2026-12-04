# Catalan numbers supported on one prescribed prime

Write \(B_n=\binom{2n}{n}\) and \(C_n=B_n/(n+1)\). Let \(S\) be a finite set of primes, let \(p\in S\), and prescribe \(b\in\mathbb F_p^\times\). There are arbitrarily large positive indices \(t\) such that
\[
 C_t\equiv b\pmod p,\qquad C_t\equiv0\pmod q\quad(q\in S\setminus\{p\}).
\]
One can also obtain the zero vector on all of \(S\). In fact, the construction can impose arbitrary fixed lower bounds on the valuations at the external primes. Only residues modulo primes are prescribed at the selected nonzero coordinate.

## Construction for odd \(p\)

1. Choose a positive integer \(a\) such that \(B_a\equiv b\pmod p\). For \(p\ge5\), Burns proved that every nonzero residue is a product of central binomial coefficients modulo \(p\). By Kummer, each nonzero factor \(B_n\) comes from an index whose base-\(p\) digits are at most \((p-1)/2\). Lucas's theorem expresses it as the product of \(B_d\) over those digits. Thus the digit products \(B_d\), \(0\le d\le(p-1)/2\), generate the nonzero residues. A breadth-first search in \(\mathbb F_p^\times\), with a step multiplying by any nonzero \(B_d\), gives an explicit digit word for \(b\). Regard the word as the digits of \(a\). Doubling creates no carries, and Lucas gives the required \(B_a\). To ensure a positive \(a\) for \(b=1\), append \(\operatorname{ord}_p(2)\) digits equal to 1. For \(p=3\), the available digit \(1\) has \(B_1=2\), generating \(\mathbb F_3^\times\).

2. Fix \(K\ge1\) with \(P=p^K>2a\). For each external \(q\), choose \(E_q=\operatorname{ord}_P(q)\) and a positive integer \(m_q\) such that
\[
m_q\ge v_q(a+P)+1,\qquad e_q=m_qE_q>v_q(a+P).
\]
Set \(L=\operatorname{lcm}_{q\ne p}\operatorname{ord}_{q^{e_q}}(p)\), taking \(L=1\) when the collection is empty. Choose any \(k\ge1\) satisfying \(k\equiv-K\pmod L\), and set \(t=a p^k\). The common right-hand side makes the simultaneous exponent congruences compatible. Infinitely many \(k\) work.

3. At the selected prime, \(t+1\equiv1\pmod p\), and appending \(k\) zero digits gives \(B_t\equiv B_a\pmod p\). Hence \(C_t\equiv b\pmod p\).

4. Fix an external \(q\). For \(1\le j\le m_q\), write \(Q=q^{jE_q}\). Since \(Q\equiv1\pmod P\), the least nonnegative residue of \(t\bmod Q\) is
\[
 u=\frac{a+(P-a)Q}{P}.
\]
Indeed \(Pu\equiv a\pmod Q\), \(Pt\equiv a\pmod Q\), and \(Q/2<u<Q\). Doubling \(t\) therefore has a carry out of the lowest \(jE_q\) digits in base \(q\). These \(m_q\) boundaries are distinct, so Kummer gives \(v_q(B_t)\ge m_q\). Meanwhile \(P(t+1)\equiv a+P\pmod{q^{e_q}}\) and \(e_q>v_q(a+P)\). Thus \(v_q(t+1)=v_q(a+P)\), giving \(v_q(C_t)\ge1\). Raising \(m_q\) gives any prescribed external valuation. This argument also covers an external \(q=2\).

## Selected prime \(p=2\)

Here \(b=1\). Set \(t=2^k-1\), whose Catalan number is odd since \(v_2(B_t)=k=v_2(t+1)\). For every external odd \(q\), take \(E_q=\operatorname{ord}_4(q)\). Choose \(m_q\ge1\), large enough that \(q^{E_q}\ge5\) (one may increase \(E_q\) by a positive integer factor). Impose \(k\equiv-2\) modulo each \(\operatorname{ord}_{q^{m_qE_q}}(2)\). For \(Q=q^{jE_q}\), \(1\le j\le m_q\), the least residue of \(t\bmod Q\) is \(3(Q-1)/4>Q/2\). Consequently \(v_q(B_t)\ge m_q\), while \(q\nmid t+1\). This handles arbitrary external valuation bounds. To obtain zero on all of \(S\), use the odd-prime construction with an auxiliary prime outside \(S\).

## A positive-index example

For \(S=\{2,3,5,7,11\}\), choose \(p=5\) and \(b=3\). The digit word \(111\) in base 5 gives \(a=31\), with \(B_{31}\equiv 2^3\equiv3\pmod5\), so the preceding recipe applies. A much smaller directly verified index is \(t=129\). Iteration of \(C_0=1,\ C_{n+1}=(4n+2)C_n/(n+2)\) gives \(C_{129}\equiv1848\pmod{2310}\), hence coordinates \((0,0,3,0,0)\) in the displayed prime order. For \(s=3\), we have \(F_s=2\). Since \(467\) is an odd prime, the number \(C_{129}+2+467\) is an eligible represented integer congruent to 7 modulo 2310. Dirichlet's theorem supplies infinitely many more by varying the prime in the class 467 modulo 2310.

## Consequence for a finite progression wheel

On a progression \(N\equiv R\bmod M\), refine to either compatible fixed parity by adjoining 2 if necessary. Let \(S\) be the primes dividing the refined modulus. For any allowed fixed Fibonacci index \(s\), if at most one prime of \(S\) divides \(R-F_s\), a suitable Catalan number makes \(R-F_s-C_t\) coprime to the refined modulus. Use the zero vector if there are no such primes and any nonzero singleton vector on the unique prime otherwise. Dirichlet then supplies infinitely many positive odd primes in this reduced residue class, hence infinitely many represented targets in the progression. A Fibonacci index class may be replaced by any sufficiently large period translate to respect the original lower index bound. This necessary condition leaves unresolved cells with two or more zero coordinates. It does not by itself decide whether a finite modulus can exclude all positive Catalan rows.

## References

- Rob Burns, *The Catalan numbers have no forbidden residue modulo primes* (2017), especially the central-binomial product result. https://arxiv.org/abs/1703.02705
- P. Erdős, R. L. Graham, I. Z. Ruzsa and E. G. Straus, *On the prime factors of the central binomial coefficient*, Math. Comp. 29 (1975), 83–92. The no-carry digit criterion appears on p. 84. https://fanchung.ucsd.edu/ron/papers/75_03_prime_factors.pdf
