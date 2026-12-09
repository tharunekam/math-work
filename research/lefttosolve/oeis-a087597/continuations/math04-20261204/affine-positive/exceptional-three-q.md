# Composite affine input denominator three times 56,598,313

Assume as in the [exceptional-prime endpoint](exceptional-q.md) that the largest joint prime is \(Q=56{,}598{,}313\), and now take \(d=3Q\). The modulus of the input cyclic tail is \(9Q^2\). Its decimal period is still \(Q-1\), since the order of ten modulo nine is one. The same descending prime-support and period argument gives \(e\mid3Q\), so it suffices to test if the cyclic difference fraction is an integer multiple of \(1/(9Q^2)\).

The eligible post-tenths residues modulo nine are \(2,5,8\), since they are five times a unit square. Each remains fixed under multiplication by ten. The component modulo \(Q^2\) consists of the \(Q\) rotation orbits represented by \(1+jQ\), as in the prime case. The Chinese remainder theorem therefore gives \(3Q\) product orbits, each intersecting the eligible residues. For a chosen small residue \(s\) and \(r=1+jQ\), the combined representative is
\[
   r+Q^2\bigl(4(s-r)\bmod9\bigr),
\]
because \(Q^2\equiv7\pmod9\) and its inverse is four.

For each representative the program computes the initial eighteen difference digits, tests all possible numerator values of the denominator \(9Q^2\) by the exact decimal interval, and follows any candidate by long division until the first disagreement or one whole period. Full coverage would also include an all-nines cyclic fraction only if the input alternated zero and nine, which is impossible at the stated input period. The numerical receipt also recorded zero such length-eighteen prefixes. The code has compile-time input modulus \(9Q^2\), target denominator \(9Q^2<10^{18}\), and unsigned 128-bit endpoint products.

All 169,794,939 orbits were checked. Across the three small residues, 4,894,102 candidates passed the initial prefix test, and none matched beyond 24 digits. Thus \(d=3Q\) does not give an affine endpoint at this joint-prime maximum. The result leaves all larger output prime factors and other input denominators outside its scope. [Source](exceptional_three_prime.cpp) · [Three batch receipts](exceptional-three-q-orbits.jsonl)
