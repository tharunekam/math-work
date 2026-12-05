# The first useful pure slice can stay four levels above the core

For every maximal selector depth \(k\ge4\) there is an integer \(n\equiv1\pmod8\) whose selected first root is 1. Its ternary core fails, and the lowest pure slice that gives a representation is exactly level 4. These integers are represented with first root 1, so neither their size nor primitivity removes the need to examine the pure slices.

Write \(T(m)\) for \(m=4^c25^d+x^2+y^2\), and \(P(m)\) for the same condition with \(d=0\), with all witnesses natural. The checked 25-adic descent gives
\[
T(25^k m)\iff T(m)\ \lor\ \exists i\in\{1,\ldots,k\},\ P(25^i m).
\]
Also \(T(4m)\iff T(m)\) and \(P(4m)\iff P(m)\). A sum of three squares divisible by 4 has all three roots even, since squares are 0 or 1 modulo 4. Divide the roots by 2, decrementing \(c\), or double all three roots for the converse. The identical argument applies with coefficient 5 multiplying the restricted square, since \(5\equiv1\pmod4\).

**The fixed calculation.** Every \(214\cdot25^i\) is 6 modulo 8. An offset with \(c\ge2\) leaves 6 modulo 8, which two squares cannot attain. At 214 the possible offsets are therefore \(1,4,25,100\). Their residuals \(213,210,189,114\) have respective 3-adic valuations \(1,1,3,1\), so \(T(214)\) fails. For the first three pure slices the following exact valuations rule out offsets 1 and 4. An odd valuation at a prime congruent to 3 modulo 4 rules out a sum of two squares.

| Level \(i\) | \(214\cdot25^i-1\) | \(214\cdot25^i-4\) |
| --- | --- | --- |
| 1 | \(5349\), \(v_3=1\) | \(5346\), \(v_3=5\) |
| 2 | \(133749\), \(v_7=1\) | \(133746\), \(v_3=1\) |
| 3 | \(3343749\), \(v_3=1\) | \(3343746\), \(v_3=1\) |

The following roots certify the pure slice at level 4.
\[
214\cdot25^4=83\,593\,750=2^2+1815^2+8961^2.
\]

**Maximal-depth construction.** Fix \(k\ge4\) and \(E=2\cdot5^{2k-1}\). Let \(j\) be least such that \(n=1+214\cdot25^k4^j\ge9^E\). Since \(214\cdot25^k=535E\) and \(1+535E<9^E\) for \(E\ge4\) (by induction), \(j\ge1\). Thus \(n\equiv1\pmod8\), and minimality gives \(n<4\cdot9^E<9^{25E}\). The selector's depth threshold is \(9^E\) at \(k\) and \(9^{25E}\) at \(k+1\), so its largest allowed depth is exactly \(k\). The order of 9 modulo \(25^k\) is \(E\), because it is 2 modulo 5 and \(v_5(9^{2\cdot5^h}-1)=h+1\) for \(h\ge0\), by the binomial lifting calculation in the selection note. Since \(n\equiv1\pmod{25^k}\), the unique selected exponent \(0\le b<E\) is zero.

The core is \(214\cdot4^j\), coprime to 5. Reversibility of multiplication by 4 carries the fixed calculation to this core and every pure slice. Hence \(T(214\cdot4^j)\) and the first three pure alternatives fail, while the fourth succeeds. Explicitly, multiply the three displayed roots for level 4 by \(L=2^j5^{k-4}\). The full four roots are \(1,2L,1815L,8961L\), and \(2L\) has only the allowed factors 2 and 5. Their gcd is 1.

**Failure of a whole selected branch.** For every \(k\ge1\), take \(N=4^{2E}\) with the same definition of \(E\). Then \(9^E\le N=16^E<9^{25E}\), and \(N\equiv1\pmod{25^k}\) since \(\varphi(25^k)=2E\). Again the selector fixes the first root at 1. Now \(N-1\equiv7\pmod8\), which no three squares can attain. The entire first-root branch fails. Four copies of \(2^{2E-1}\) give a valid Sun representation. These inputs are divisible by 4. For inputs congruent to 7 modulo 8, failure of a whole selected first-root branch at arbitrarily large depths remains open here.
