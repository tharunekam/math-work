# Exact test for a direction quotient supported above two

Let (K=\mathbb Q(\zeta_m)), with even (m), field degree (D), and ring of integers (O=\mathbb Z[\zeta_m]). For two nonzero sparse integral sums (a,b) put (u=a\bar b) and (\eta=u/\bar u). Under every complex embedding the modulus of (\eta) equals one. Its valuations vanish away from the primes over two if and only if its reduced power-basis denominator is a power of two. Indeed integrality away from two suffices: conjugation interchanges the valuations of this quotient with their negatives. When both norms are odd, the dyadic valuations also vanish, so Kronecker's theorem makes (\eta) a root of unity. The split-field torsion comparator settles precisely that case.

## A denominator bound before reconstruction

Write (e,f,g) for the ramification index, residue degree and number of primes above two, so (D=efg). Each conjugate of a sum of (L_a) unit roots has modulus at most (L_a), giving (2^{f v_P(a)}\leq |N(a)|\leq L_a^D). At each dyadic prime (P), the denominator valuation of (\eta) is at most (v_P(\bar a)+v_P(b)). A factor with odd norm contributes zero at all dyadic primes. Put (L) equal to the product of the lengths of the factors of even norm, and (B=2^{\lceil \log_2 L^g\rceil}). Then (e v_2(B)\geq v_P(\bar a)+v_P(b)) at every dyadic prime. Consequently (B\eta\in O) holds exactly for quotients supported above two. The resultant of the sparse word with the monic cyclotomic polynomial modulo two detects norm parity by a polynomial gcd. Ramification index and residue degree are (\varphi(2^{v_2(m)})) and the order of two modulo the odd part of (m), using degree one for odd part one.

## Bounding every integral coordinate

Put (A=B\eta) and let (C) be the largest absolute coefficient in any of the (m) root-of-unity expansions in the power basis. If (A\in O), each (\mathrm{Tr}(A\zeta^{-j})) is an integer of absolute value at most (DB). Fourier orthogonality gives
\[
m A=\sum_{j=0}^{m-1}\mathrm{Tr}(A\zeta^{-j})\zeta^j.
\]
In the expanded double sum, a Galois term with exponent (k) survives exactly when (k=1\pmod m). Dividing by (m) bounds each power-basis coordinate of (A) by (CDB). At a split prime avoiding all conjugate denominators, Lagrange interpolation at all primitive roots obtains the coordinates modulo that prime. A trace residue whose least absolute representative exceeds (DB) already excludes integrality. Otherwise combine suitable split primes through a product strictly greater than (2CDB), lift each residue to its centered representative, and verify (A\bar u=Bu) by exact integer polynomial reduction modulo (\Phi_m). A successful identity exhibits the integral multiple. Failure excludes it by the uniqueness of the bounded lift. There are only finitely many bad denominator primes.

The implementation is `dyadic-direction.mjs`. The adjacent comparison replay uses independent characteristic-zero denominator and root tests, including the non-torsion phase ((1+\sqrt{-15})/4). Its companion two-core searches establish dyadic support at the listed conductors when every local branch terminates. Further analysis of the resulting dyadic units is required whenever conjugation interchanges primes above two.
