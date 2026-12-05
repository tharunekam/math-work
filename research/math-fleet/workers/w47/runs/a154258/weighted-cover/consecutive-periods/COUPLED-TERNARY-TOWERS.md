# Coupled ternary Fibonacci periods

Let \(T_p\) be the full Fibonacci pair period and \(d_p=T_p/\gcd(T_p,6)\). For \(Q=3^j,\ j\ge1\), all characteristics with \(d_p=Q\) or \(2Q\) together leave at least \(74343347578178382962/2^{72}>0.0157428\) of every one of the 36 prescribed pairs \((i,k)\bmod6\), where \(s=2i,t=2k\). This holds simultaneously for every assignment of one forbidden residue of \(F_s+F_t^2\) at each characteristic. Even omitting all external supplementary integer factor hints, the same arithmetic gives a positive lower bound \(8165559209952453083/2^{72}>0.0017291\).

Together with the independent dyadic and doubled odd prime-power families in DOUBLED-PRIME-POWER-TOWERS.md, this proves an unrestricted necessary condition: every finite full-progression cover needs a characteristic \(p\) for which \(d_p\) is divisible by either \(4q\) for an odd prime \(q\), or \(qr\) for distinct odd primes \(q,r\). There is no bound on the number of covering primes or the number of distinct permitted odd bases.

## The finite layers

The true periods are \(6Q\) and \(12Q\). In the first case the ordinary even Binet variable has order \(3Q\); in the second it has order \(6Q\). In both cases the squared-coordinate variable has order \(3Q\). Consequently, on each fixed mod-six phase pair the two variables independently take all values in cosets of size \(Q\). The preceding torus-curve argument gives a per-characteristic upper hit probability
\[
 A(Q,p)=\min\big(2/Q,\max(3\sqrt[3]{32}\,Q^{-4/3},48/p)\big).
\]
The respective integer supports are \(L_Q^2+3\) and \(L_Q^2+1\), from the exact order and the triple-angle identities for \(L_{3Q}\) and \(F_{3Q}\). None of the exceptional characteristics \(2,3,5\) has these true periods.

The twenty verified primitive groups for \(j=1,\ldots,10\) are in coupled-ternary-primitive-parts.json at W47 commit 8239a604c1aee896b4faaa65028248f64371e8c3, blob 0b8ff3c7cd3b29198687cb9d1c0f43dc4ed0b299. Both groups at each \(j\le4\) are completely factored. On every fixed phase, build the \(81^2\) residues for every recognized prime; branch on six possible individual choices of forbidden class in succession and charge the other primes by their greatest remaining fibre sizes. The sum of these upper sizes safely prunes branches and bounds the simultaneous coverage. The least surviving number across all 36 phases is 2681/6561 of each grid, expressed as a fraction.

At \(j=5,6,7\) there are seven recognized \(6Q\)-period primes. The exact maximum cell sizes for them across all phases are:

| \(Q\) | \(p\) | largest fibre on a \(Q^2\)-point phase |
| ---: | ---: | ---: |
| 243 | 1459 | 72 |
| 243 | 58321 | 12 |
| 729 | 1277209 | 12 |
| 729 | 61848361 | 4 |
| 729 | 710039695609 | 2 |
| 2187 | 52489 | 150 |
| 2187 | 183709 | 66 |

The phase for \(k\) depends only on its residue modulo three, and opposite residues give the same squared multiset since \(F_{-2k}^2=F_{2k}^2\). At full period \(6Q\) the ordinary coordinate also depends only on \(i\bmod3\). Thus the indicated six counts per prime cover all 36 phases. All remaining recognized primes have the analytic charge \(A\); unfactored prime slots retain their certified count and characteristic lower bound.

Optional factorizations of the residual integers refine two slot counts. Three factors from \(F_{729}\) exactly partition the recorded period-2916 residual; their individual sizes allow at most 2, 3, and 4 prime divisors above the known cutoff, reducing the bound of 11 to 9. Two entries from \(F_{2187}\) similarly give three pieces with upper counts 1, 3 and 26, reducing 31 to 30 for period 8748. The analogous \(L_{729}\) split leaves the count of ten unchanged. Exact division, every input integer and a second complete calculation without these hints are in the replay. Primality of the supplied pieces is not required. The numeric hints are in the World Integer Factorization Center mirrors of Blair Kelly's tables at https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/f1000.txt , https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/l1000.txt and https://www.asahi-net.or.jp/~kc2h-msm/mathland/matha1/fibonacci.txt .

## Medium and infinite layers

For \(11\le j\le20\), test all arithmetically possible primes below \(B=2^{20}Q\). The \(6Q\)-period primes are \(1\bmod6Q\); for \(12Q\) the split and nonsplit possibilities are \(1,6Q-1\bmod12Q\). After trial by the primes through 97 and the necessary quadratic character of 5, retain every candidate whose Fibonacci state returns at the indicated period. The occasional composite or shorter-period positive only enlarges the upper bound. The product of both primitive supporting integers is below \(2\phi^{4Q}\) by the Binet formulas \(L_Q^2+3=\phi^{2Q}+1+\phi^{-2Q}\), \(L_Q^2+1=\phi^{2Q}-1+\phi^{-2Q}\). The number of remaining characteristics is therefore at most \((1+2.8Q)/\lfloor\log_2 B\rfloor\). Charge each at \(B\), in addition to the charge of every candidate retained in the scan.

For \(j\ge21\), all true-period characteristics are at least \(6Q-1\), and hence their count is at most \((1+2.8Q)/\log_2(6Q-1)\le2Q/j\). Charge \(10Q^{-4/3}\) to every characteristic, and \(48/p\) only when \(p<6Q^{4/3}\). The same harmonic-sum argument as in DOUBLED-PRIME-POWER-TOWERS.md bounds the latter total at each \(j\) by \((288+32\log Q)/Q\). Thus the entire omitted charge is bounded by
\[
 \frac{20}{21}\frac{(7/10)^{21}}{1-7/10}
 +\sum_{j\ge21}\frac{288+64j}{3^j}<\frac1{500}.
\]
Here \(3^{-1/3}<7/10\). The replay rounds the upper charges upwards on a \(2^{-72}\) grid and verifies the two claimed positive rational bounds.

For the unrestricted corollary, condition on a single mod-six pair, then take independent finer ternary, binary, and other odd-prime coordinates. Each odd tower has a positive bound on every individual phase, and these conditional lower bounds multiply by CRT. For each input parity, the normalized dyadic bound \(47276155275429431/2^{60}\) holds on the average over its four eligible mod-three phase pairs. Taking that average after multiplying the other bounds proves the result.
