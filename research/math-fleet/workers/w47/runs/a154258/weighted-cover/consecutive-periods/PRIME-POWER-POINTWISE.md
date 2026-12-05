# Pointwise avoidance of every small normalized prime-power period

Let \(H\to\infty\), \(H\le n/2\), \(L=\log_\phi H\), and \(K=\lfloor c\log L\rfloor\), where \(0<c<1\) is fixed and unsubscripted logarithms are natural. Put \(Q_q=q^{\lfloor\log K/\log q\rfloor}\) for each prime \(q\le K\) and
\[
 \mathcal G(K)=\operatorname{lcm}_{q\le K}
     \gcd(F_{6Q_q},F_{6Q_q+1}-1).
\]
Uniformly in every sufficiently large integer \(n\), there are at least
\[
 L^2\exp\!\left(-O\!\left(\frac{(\log L)^{2/3}}
 {(\log\log L)^2}\right)\right)=L^{2-o(1)}
\]
distinct positive odd integers \(n-F_s-F_t^2=n-o(H)\), each individually coprime to \(\mathcal G(K)\). Both indices exceed one. Every prime divisor of every one of these residuals has a normalized Fibonacci period which either has two distinct prime divisors or exceeds \(K\).

The explicit integer being avoided satisfies \(\log\mathcal G(K)\asymp K^2/\log K\). The implied constants in this note can depend on the fixed \(c\).

## Quantitative product over the normalized towers

Denote by \(U_q\) a common upper bound on the mass forbidden on any of the nine mod-three even-index cells by the entire normalized \(q\)-power tower, \(q\ge5\). The preceding PRIME-POWER-TOWERS.md proves a choice \(U_q\le4/5\) for all such \(q\). Its geometric and harmonic arguments, now summed from \(j=1\), give the stronger estimate for large \(q\)
\[
 U_q\ll\sum_{j\ge1}\left(\frac{q^{-j/3}}{j\log q}
             +\frac{1+j\log q}{q^j}\right)
 \ll\frac{q^{-1/3}}{\log q}.
\]
Since \(-\log(1-x)\le5x\) on \(0\le x\le4/5\), partial summation with the Chebyshev prime bound gives
\[
 \prod_{5\le q\le K,\ q\ {\rm prime}}(1-U_q)
 \ \ge\ \exp\!\big(-O(K^{2/3}/(\log K)^2)\big).
\]
In particular, the prime-power tower theorem also gives positive Haar measure uniformly for any infinite list of distinct pure normalized towers for which \(\sum_q q^{-1/3}/\log q\) converges. This formulation concerns the profinite measure; any finite subfamily has actual periodic integer index representatives.

For the pointwise assertion, use all odd prime divisors of \(\mathcal G(K)\) and assign the forbidden residue \(n\bmod p\). The return-time characterization gives \(p\mid\gcd(F_D,F_{D+1}-1)\) exactly when \(T_p\mid D\). Also \(T_p\mid 6Q_q\) exactly when \(d_p=T_p/\gcd(T_p,6)\) divides \(Q_q\). Thus these are all and only the odd primes having normalized period 1 or a prime power of size at most \(K\). The finite dyadic and ternary lower bounds are absolute, allowing us to retain the displayed Euler-product lower bound on the eligible parity grid.

All these shifts are periodic in both indices modulo \(P=6\operatorname{lcm}(1,\ldots,K)\). The standard prime number theorem estimate \(\log\operatorname{lcm}(1,\ldots,K)=(1+o(1))K\) yields \(P=L^{c+o(1)}=o(L)\). Use the disjoint index ranges \(L/3\le s\le L/2\) and \(L/20\le t\le L/10\), and take entire aligned \(P\)-blocks in each. They cover comparable fractions of these ranges. The eligible even pairs of each parity have fixed positive density, so periodic counting gives the asserted number of escaping pairs. The shifts are distinct: for fixed \(s\), \(F_t^2\) increases strictly over the indicated range, while its maximum is \(O(\phi^{L/5})\), much smaller than \(F_{s+1}-F_s=F_{s-1}\gg\phi^{L/3}\). The shifts are \(O(H^{1/2})=o(H)\) and their residuals are odd by the cell choice.

## Size of the modulus

For odd \(u\), the Fibonacci matrix satisfies \(A^{2u}-I=L_u A^u\) by Cayley–Hamilton and \(\det A^u=-1\). The entries of \(A^u\) have gcd 1. The gcd of the entries on the left is \(\gcd(F_{2u},F_{2u+1}-1)\), because one entry is \(F_{2u+1}-1-F_{2u}\). Hence this gcd equals \(L_u\). For an odd prime \(q\), this gives \(G_{6Q_q}=L_{3Q_q}\). Its 2-adic valuation is exactly 2, since \(L_u=4\bmod 8\) for \(u=3,9\bmod12\), as a single length-12 recurrence check shows. The odd parts for distinct \(q\) are coprime: an odd prime common to two of these gcds would have \(T_p\mid6\), but \(G_6=4\). For \(K/2<q\le K\), the individual logarithms therefore contribute \(\gg q\) each to the lcm. The prime number theorem gives the lower bound \(\gg K^2/\log K\). Every term, including \(q=2\), is at most \(F_{6K+1}\), so the corresponding upper bound follows from \(\pi(K)\ll K/\log K\).

## Additional large specified prime powers

The same proof allows finitely many additional specified pure powers \(q_i^{e_i}\), provided
\[
 \log\operatorname{lcm}(1,\ldots,K,q_1^{e_1},\ldots,q_m^{e_m})
 \le (1-\epsilon)\log L .
\]
For instance the normalized dyadic and ternary exponents may grow to powers of \(L\) whose exponents sum to less than \(1-c\), alongside every prime power up to \(K\). The survival product for a fixed number of extra prime bases retains the same order of magnitude.

Finally, for \(H=\exp(c_\eta(\log n)^{1/3})\) with \(c_\eta>0\) sufficiently small, combine with the previously verified pairwise-coprime divisor theorem on W47 at b0ed8461 and the strict diagonal dominance argument at 1b6e05b1. This yields \((\log n)^{2/3-o(1)}\) distinct, multiplicatively independent surviving residuals, each with a pairwise coprime divisor at least \(n^{1-\eta}/2\). The pure-power period exclusion holds for every prime factor of every selected residual.

For any finite covering family, there is also a quantitative bound on its required mixed characteristics. Let \(r\) count the different pure bases \(q\ge5\) occurring outside the mixed characteristics, let \(m\) be the number of mixed characteristics, and write \(C_0=(47276155275429431/2^{60})(959971429/6198845922)\). On the four admissible even-even cells any prime of period \(T\) has conditional mass at most \(9/T\) by the fixed squared-index bound \(2/(T/2)\) and conditioning cost at most \(9/4\). A full cover must therefore satisfy
\[
 9\sum_{p:\,d_p\ {\rm mixed}}\frac1{T_p}\ \ge\ C_0 5^{-r},
 \qquad
 \min_{p:\,d_p\ {\rm mixed}} T_p\ \le\ \frac{9m\,5^r}{C_0}.
\]
For the double-root characteristic \(5\), each ordinary coordinate is handled directly modulo \(5\): on its full even-index orbit \(F_{2i}\bmod5\) takes each of the five residues twice, so the same \(2/(T_5/2)\) bound holds. These bounds describe the necessary structure of modular covers, independently of a bound on any individual witness prime.
