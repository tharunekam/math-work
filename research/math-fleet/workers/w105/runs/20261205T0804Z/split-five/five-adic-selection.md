# Selecting a small ternary problem at 5

Write \(T(m)\) when \(m=(2^c5^d)^2+x^2+y^2\) for natural \(c,d,x,y\).
For any \(m\) with \(T(m)\), multiplying the three coordinates by \(5^k\)
shows \(T(25^k m)\). Consequently \(n=9^b+25^k m\) is represented as
soon as \(T(m)\) holds. The following selection bound works uniformly in
the input and keeps the first restricted root odd. W25’s earlier
`analytic/unit-avoidance.md` uses the same generator in a joint 3/5-adic
sieve. Here it selects a single whole ternary target for the exact descent.

**Selection theorem.** Suppose \(k\ge1\), \(n\bmod5\in\{1,4\}\), and
\(9^{2\cdot5^{2k-1}}\le n\). There exist \(0\le b<2\cdot5^{2k-1}\) and
a positive integer \(m<n/25^k\) with \(n=9^b+25^km\). If additionally
\(n\equiv7\pmod8\), every such \(m\) is \(6\pmod8\).

*Proof.* For each \(h\ge1\),
\[
9^{2\cdot5^{h-1}}\equiv1+5^h\pmod{5^{h+1}}.
\]
The base follows from \(81=1+5\cdot16\). If \(A=1+5^h u\), where
\(u\equiv1\pmod5\), expanding \(A^5\) gives
\(1+5^{h+1}u\pmod{5^{h+2}}\): the coefficients of the quadratic, cubic
and quartic terms are divisible by five, and \(5h\ge h+2\).

Start with \(b_1=0\) or \(1\) so that \(9^{b_1}\equiv n\pmod5\).
Suppose \(0\le b_h<e_h=2\cdot5^{h-1}\) works modulo \(5^h\).
The five exponents \(b_h+je_h\), for \(0\le j<5\), produce the residues
\[
9^{b_h}+j5^h9^{b_h}\pmod{5^{h+1}}.
\]
Since \(5\nmid9\), these are exactly the five lifts of \(n\bmod5^h\).
The selected exponent is less than \(5e_h=e_{h+1}\).
Take \(h=2k\). Then \(9^b<9^{2\cdot5^{2k-1}}\le n\), so the quotient
\(m=(n-9^b)/25^k\) is a positive integer strictly smaller than \(n/25^k\).
The last assertion uses \(9\equiv25\equiv1\pmod8\).

For \(n\ge9^{10}\), let \(k\) be the largest allowed integer. Maximality
gives \(n<9^{10\cdot25^k}\), hence the selected \(m\) satisfies
\(m<10n/\log_9 n\). This controls the size of a ternary target. Proving
\(T(m)\) for a selected target, obtaining a suitable alternative exponent,
or using the pure-power terms in the exact normal form remains necessary
for an unconditional conclusion about an arbitrary \(n\) in these classes.
