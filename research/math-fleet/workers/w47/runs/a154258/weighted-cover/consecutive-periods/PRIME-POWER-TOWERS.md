# Every finite cover needs two different primes in one normalized Fibonacci period

Write \(T_p\) for the true full Fibonacci pair period modulo the odd prime \(p\), and put \(d_p=T_p/\gcd(T_p,6)\). Suppose that every \(d_p\) in a finite family of odd characteristics is 1 or a power of a single prime. Assign each \(p\) any forbidden residue for \(F_s+F_t^2\). For each input parity, a positive proportion of the admissible even-even index pairs escape every assigned residue. Thus any finite full-progression covering requires some \(p\) for which \(d_p\) has at least two distinct prime divisors. The prime supporting the normalized period is allowed to vary arbitrarily with the characteristic.

If \(r\) different odd primes at least 5 occur in the normalized periods, the surviving proportion conditional on the parity restriction is at least
\[
 \frac{47276155275429431}{2^{60}}\,
 \frac{959971429}{6198845922}\,5^{-r}.
\]
Here \(s=2i,\ t=2k\) and the four allowed pairs \((i,k)\bmod3\) out of nine in each input parity have the usual Fibonacci parities. A finite family is periodic, so positive measure yields infinitely many actual index pairs with \(s,t>1\).

## An odd prime-power tower on each of nine cells

Fix a prime \(q\ge5\) and \(Q=q^j,\ j\ge1\). The full period of a prime with \(d_p=Q\) is \(2mQ,\ m=1,3\). Indeed the determinant of the Fibonacci transition matrix is \(-1\), hence every odd-characteristic full period is even, and its 2-adic valuation is exactly one in these towers. The exceptional \(p=3,5\) have periods 8 and 20. For all others the distinct characteristic roots are \(\alpha,\beta=-1/\alpha\). The order of \(\alpha^2\) is \(mQ\). The nonsplit case would have \(\alpha^{p+1}=-1\) although the parity of \(p+1\) and the odd order of \(\alpha^2\) make this impossible. Hence \(p\equiv1\bmod 2mQ\). Also \(p\mid L_{mQ}\), since \(mQ\) is odd and \(\alpha^{2mQ}=1\), giving \(L_{mQ}=\alpha^{mQ}-\alpha^{-mQ}=0\).

For \(m=1\) all such primes divide \(L_Q\). For \(m=3\) they divide \(L_Q^2+3\), because \(L_{3Q}=L_Q(L_Q^2+3)\) and \(p\mid L_Q\) would imply \(T_p\mid2Q\). Exact prime multiplicities are unnecessary. At odd \(Q\), \(L_Q=\phi^Q-\phi^{-Q}<\phi^Q\) and \(L_Q^2+3=\phi^{2Q}+1+\phi^{-2Q}<2\phi^{2Q}\). If \(K\) is the number of such characteristics of both full periods together, the resulting product bound and \(p\ge 2Q+1\) give
\[
 K\le\frac{1+2.1Q}{\log_2(2Q+1)}.
\]

On a fixed cell \(i\equiv a,\ k\equiv b\bmod3\), the Binet variables \(\alpha^{2i}\) and \(\alpha^{4k}\) range independently over cosets of the group of \(Q\)-th roots of unity. This uses \((Q,6)=1\) and holds for both \(m=1\) and \(m=3\). The split-coordinate curve is the same torus curve as in DYADIC-COVER.md, after multiplying each variable by a fixed nonzero constant. That argument establishes absence of multiplicatively dependent components uniformly in the forbidden residue and in characteristic \(p\ge7\), including the singular levels. Corvaja–Zannier, *JEMS* 2013, Corollary 2 gives a per-prime maximum hit probability at most \(\max(3\sqrt[3]{32}Q^{-4/3},48/p)\). Fixing the squared coordinate also gives the bound \(2/Q\). These are genuine counts on each fixed cell.

Each prime may be charged \(10Q^{-4/3}\) and, only for \(p<6Q^{4/3}\), an additional \(48/p\). For larger \(p\) the former already dominates \(48/p\). The \(i\)-th prime in each progression is at least \(2mQi\). The counts below the threshold are at most \(3Q^{1/3}/m\). Harmonic summation therefore bounds the total additional characteristic-dependent charge by
\[
 \frac{32+24\log 3+(32/3)\log Q}{Q}
 \le\frac{64+11\log Q}{Q},
\]
with natural logarithms in this formula.

## A uniform estimate for \(q\ge64\)

In the first layer use the linear bound \(2K/q\), which is at most \((4.2+1/32)/7\). For \(j\ge2\), the geometric terms sum to at most
\[
 \sum_{j\ge2}\frac{22}{6j}\,(1/4)^j
 \le \frac{11}{6}\sum_{j\ge2}4^{-j}=\frac{11}{72}.
\]
Indeed \(Q\ge4096\), \(10(1+2.1Q)<22Q\) and \(\log_2 Q\ge6j\). The characteristic-dependent charges decrease in \(q\) for \(q\ge64\), so they sum to at most
\[
 \sum_{j\ge2}\frac{64+47j}{64^j}
 =\frac1{63}+\frac{47\cdot127}{64\cdot63^2}.
\]
Here \(\log64<4.2\). The three upper bounds sum to less than \(4/5\). Consequently every one of the nine cells retains more than \(1/5\).

## A small exact certificate for \(5\le q<64\)

The accompanying program handles the sixteen odd primes in this range, using exact integer counts and rounding every upper charge upward on the \(2^{-72}\) grid. For \(Q\le3125\) compute \(L_Q\) exactly by Fibonacci doubling. For each of \(m=1,3\) divide the appropriate supporting integer by every attained divisor in the progression \(2mQi+1,\ 1\le i\le100000\), removing its full multiplicity. A composite divisor at this stage causes no omission: every one of its divisors which is itself a possible exact-period prime has already occurred earlier in the increasing progression. For \(Q\le125\) the code enumerates the \(Q^2\) pairs on each fixed cell for each candidate divisor. For larger \(Q\) it charges the minimum of the linear and C–Z bounds. A composite candidate costs only an unnecessary extra nonnegative charge. Every untested actual prime divides the residual integer \(R\) and exceeds the tested bound \(B\), so there are at most \(\lfloor\log_2 R\rfloor/\lfloor\log_2 B\rfloor\) of them.

Above the trial range through \(j=18\), use the proved count upper bound with downward-rounded logarithm in the denominator, the per-layer bounds above, and their minimum with \(2K/Q\). For all \(j\ge19\), use \(K\le3Q/(2j)\), \(5^{-1/3}<3/5\) and the fact that the characteristic-dependent term decreases in \(q\). The resulting omitted charge is at most
\[
 \frac{15}{19}\frac{(3/5)^{19}}{1-3/5}
 +\sum_{j\ge19}\frac{64+22j}{5^j}<\frac1{1000}.
\]
The largest of the 144 certified nine-cell upper bounds is less than 0.796107, at \(q=5\). All are strictly below \(4/5\). The software needs only the standard Node runtime, and the JSON records every divisor, residual cofactor, layer bound and phase bound. In combination with the uniform large-\(q\) estimate this proves the \(1/5\) survival claim for every odd prime \(q\ge5\).

## Combining different primes

For a fixed mod-three cell, a finite normalized \(q\)-tower, \(q\ge5\), depends only on a pair of residues modulo a power of \(q\). Conditional on the cell these residues are independent across different \(q\), and independent of the remaining 2- and 3-adic coordinates. The same CRT statement applies to the higher ternary digits on the pure normalized-3 tower, whose nine-cell lower bound is \(959971429/6198845922\) at W47 commit 010f8242801b5f9d1f92c285a461dcf236352490. The dyadic tower may have different survival fractions across the four admissible cells, but their average is at least \(47276155275429431/2^{60}\) by MIXED-PERIOD-CUTOFF.md. Multiply the fixed-cell bounds, then average over the four eligible cells. This proves the claimed unrestricted obstruction.

For a fixed modulus whose odd characteristics have normalized prime-power periods, this modular result also supplies coprime shift classes for each admissible input parity. The previously proved progression-to-representations argument then gives a positive relative lower density of represented inputs with logarithmically many disjoint prime witnesses in each progression. Constants may depend on the modulus. The unrestricted universal representation statement remains open.
