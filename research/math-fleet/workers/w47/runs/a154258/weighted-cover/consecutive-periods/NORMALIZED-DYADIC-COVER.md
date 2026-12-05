# Every finite family of normalized dyadic Fibonacci periods leaves positive density

Let \(T_p\) be the true full Fibonacci pair period and \(d_p=T_p/\gcd(T_p,6)\). For every finite odd-prime family in which all \(d_p\) are powers of two, assign arbitrary forbidden residues \(r_p\bmod p\). On the even-even index grid restrict to pairs \(s=2i,t=2k\) for which at least one Fibonacci term is odd and the shift \(F_s+F_t^2\) has parity opposite to a chosen input. The **conditional surviving fraction** in any complete common-period rectangle is at least
\[
\begin{array}{c|c}
\text{input parity}&\text{lower bound}\\ \hline
0&1810441837689681/144115188075855872\\
1&1951179326045009/144115188075855872 .
\end{array}
\]
Both exceed \(1.25\%\). In particular, any finite full-progression cover contains a characteristic with \(d_p\) divisible by an odd prime. This rules out all true periods \(D\) dividing \(3\cdot2^J\), with no upper limit on \(J\) or on the number of covering primes.

## Two scales of residue-class probability

Write \(T=mN\), \(N=2^j\), \(m=1,3\), and \(H=mN/2\). For the tail only \(j\ge7\) is relevant. In the algebraic closure at characteristic \(p\), the two even-index Binet coordinates \(x=\alpha^{2i},y=\alpha^{4k}\) run independently over \(\mu_H,\mu_{H/2}\). The curve has bidegree \((2,2)\), positive Euler parameter at most 4, and no multiplicative dependence; the discriminant and boundary argument including singular \(c\) is given in the accompanying `DYADIC-COVER.md`. In the present tails \(p\ne2,3,5\). Corvaja–Zannier Corollary 2 with the **actual two orders** \(H,H/2\) gives the unconditional even-even hit probability
\[
 \max\left(3\sqrt[3]{128}\,H^{-4/3}, \frac{48}{p}\right).
\]
Conditioning on either prescribed parity selects exactly four of the nine pairs of residue classes \(i,k\bmod3\). If \(m=1\), this selection is independent of the dyadic residues, by CRT. If \(m=3\), dividing the unconditioned upper bound by \(4/9\) is valid for any forbidden residue. Fixing the squared index gives at most two ordinary-coordinate roots. The resulting conditional bound is therefore
\[
 A_{j,m}(p)=\min\left(\frac{a_m}{N}, c_m\max\{3\sqrt[3]{128}\,H^{-4/3},48/p\}\right),
 \quad (a_1,c_1)=(4,1),\ (a_3,c_3)=(3,9/4).
\]
For \(m=3\), the crude full-grid linear bound is \(2/H\); dividing it by \(4/9\) gives \(3/N\). In both parities the same bound suffices.

Each primitive layer has a specific integer support. Put \(u=N/4\). The pure primes divide \(L_u\). Mixed primes divide \(L_{3u}\), and \(L_{3u}=L_u(L_u^2-3)\) because \(u\) is even. Any odd prime divisor of \(L_u\) has state period dividing \(N\), so mixed primes divide \(L_u^2-3\). Every exact-period prime satisfies \(p\equiv1\) or \(p\equiv mN/2-1\bmod mN\). Indeed at these orders \(4\mid T\) and \(\alpha\) itself has order \(T\); the split case has \(\alpha^{p-1}=1\) and the nonsplit case \(\alpha^{p+1}=-1\).

## Finite computations

For the bottom \(T\mid192\) the odd primes are exactly \(3,7,23,47,769,1103,2207,3167\), by division and primality certification in \(G_{192}=F_{96}\). On each of the four allowed mod-6 phase pairs take \(32^2\) cells. For even input the pairs are \((0,2),(2,0),(0,4),(4,0)\). For odd input use \((2,2),(2,4),(4,2),(4,4)\). Each prime uses the same forbidden residue on all four phases. Across the 399 attained triples of forbidden residues for 3, 7 and 23, remove their exact masks and then charge the largest surviving class of each of the other five primes. Both parity grids retain at least 1,112 of their 4,096 cells.

For \(7\le j\le12\) use the certified primitive integer parts for true period 12,288, available on W47 at commit `8ceda83b5e93ec208338beaac9da4fb12f896bd8`, file `third-largest/joint-census/residue-covers/dyadic-12288-primitive-parts.json`. That file gives each recognized prime, the lower bound for each still-unfactored prime and an upper bound on their count. Compute exact maximum conditional fibre sizes for recognized primes through \(j=9\). For subsequent recognized primes and all remaining primes use \(A_{j,m}\) at the exact characteristic or the certified lower bound. All caps are rounded upward on a \(2^{-60}\) grid by an integer cube comparison. Measured in these units the total cost is 183793480807421964 for even input and 182667580900579340 for odd input.

For \(13\le j\le25\), test both allowed arithmetic progressions up to \(B_j=2^{j+18}\) for divisibility of \(L_u\) or \(L_u^2-3\). Repeated Lucas doubling performs each modular test. Composite candidates may be retained as upper bounds. Above \(B_j\), the support-size upper bounds yield at most \(\lfloor(40+7N)/(40(j+18))\rfloor\) pure primes, and at most \(\lfloor(80+14N)/(40(j+18))\rfloor\) mixed primes. This uses \(L_u<2\phi^u\), \(L_u^2-3<4\phi^{2u}\), and \(\phi^{10}<128\). Sum \(A_{j,m}\) over all discovered candidates and charge the remaining slots at \(B_j\). All 26 classes cost at most 105558179419983212 units in either parity.

## Every layer beyond the scan

For \(j\ge26\), let \(K_1,K_3\) count the distinct primes of the two true-period types. The same support sizes and \(p\ge H-1>2^{j-2}\) give
\[
 K_1\le \frac{9N}{50(j-2)},\qquad K_3\le \frac{9N}{25(j-2)} .
\]
For every prime charge the algebraic term \(c_m C H^{-4/3}\), \(C=3\sqrt[3]{128}\). For those with \(p<8H^{4/3}\) charge also \(48c_m/p\). For all others \(48/p<C H^{-4/3}\), so the two charges dominate the maximum. The first total per layer is at most \(15\,2^{-j/3}/(j-2)\). Indeed
\[
 C\big[(9/50)2^{4/3}+(9/25)(9/4)(2/3)^{4/3}\big]<15
\]
using \(C<121/8,\ 2^{4/3}<13/5,\ (2/3)^{4/3}<3/5\). Its tail sums to at most \(1/128\), since \(2^{-26/3}<1/400\) and \(2^{-1/3}<4/5\).

For each type the \(i\)-th candidate in the two allowed progressions is at least \(iH-1\ge i mN/4\). At most \(9H^{1/3}\) candidates lie below \(8H^{4/3}\). Consequently their reciprocal sum is at most \(4(4+(j+2)/3)/(mN)\), using the elementary harmonic-sum bound. The combined coefficient \(48\sum_m4c_m/m\) equals 336. Summing \(336(4+(j+2)/3)2^{-j}\) over \(j\ge26\) gives \(9184/2^{26}\). Thus the full infinite tail costs at most \(1/128+9184/2^{26}=16671/2097152\). Subtracting these costs from \(1112/4096\) proves the stated fractions.

The proof gives positive Haar measure for infinite simultaneous forbidden assignments in the compatible profinite index space. The periodic integer-pair statement concerns finite prime sets. No conclusion of primality follows just from coprimality.
