# Independent certification of nearest finite totient ratios

For odd squarefree supports of size at most eight, the closest ratios to \(1/2\) on either side extend the same seven-prime prefix
\[
(3,5,17,257,65537,4294967311,1229782942255939601).
\]
Its left and right final primes are 88962710886098567818446141338419129 and 88962710886098567818446141338419231. The left and right signed gaps are respectively
\[
-\frac{71}{15828727856407121251332370669837975147816665606447149494039557124915342},\quad
\frac{31}{15828727856407121251332370669837993296209686370554984457052390162431938}.
\]
The rank-seven nearest ratios to \(3/4\) and \(5/8\) use the same two patterns with factor 3 or factor 5 removed, respectively. Their gaps are the displayed gaps multiplied by \(3/2\) or \(5/4\). The search independently covers all odd supports at each centre. A support containing 2 has ratio at most \(1/2\), so the latter two conclusions also apply to unrestricted squarefree supports. The centre \(1/2\) is attained by \(\{2\}\), hence its odd-support restriction matters. The exact rank-six and rank-seven results at \(1/2\), each complete closed-band inventory, and the uniqueness comparisons are in the accompanying JSON.

## Search proof

Fix a reduced centre \(a/b\) with \(a\) odd and \(b\) even. A prefix has denominator \(d\), numerator \(A\), and signed defect \(E=bA-ad\), which is odd. Let \(B=h/v>0\) be the larger of the two seed-neighbor distances. Absolute rational arithmetic compares all gaps. Every proper visited prefix is checked to be outside the closed target interval. Ratios decrease with additional factors, so a prefix below the interval has no useful descendants.

Set \(T_0=\lceil1/(bB)\rceil\) and \(T_j=\lceil\sqrt{T_{j-1}/(2bj)}\rceil\). If any descendant in at most \(j\) further primes hits the interval, then \(d\ge T_j\). For \(j=0\) this follows from the nonzero integral defect. If \(d<T_j\), the code checks \(bdB\le1/2\), so a prefix above the interval and a successful continuation with least new factor \(p\) require
\[
p\le\frac{jbA}{E-bdB}\le 2bjd .
\]
Indeed the relative drop in the ratio is at most the sum of the reciprocals of its remaining factors, at most \(j/p\). Thus \(dp\le2bjd^2<T_{j-1}\), contradicting induction. The \(T_j\) are checked to be decreasing, so this also handles shorter completions.

For \(j\ge2\) put \(C=\lfloor jbA/(E-bdB)\rfloor\). The exact run checks \(bdCB<1\); this excludes any first-child hit irrespective of its sign. A child which can continue successfully must have positive integral defect \(E_1=Ep-bA\). If \(r\) is the second new prime, then \(dpr\ge T_{j-2}\) and
\[
 r(E_1-bdpB)\le (j-1)bA(p-1).
\]
Therefore
\[
0<E_1\le bdCB+\frac{(j-1)bA(C-1)dC}{T_{j-2}}.
\]
This inequality and \(p\le C\) give a shorter safe interval in \(p\). Substituting its new upper endpoint back into the same bound is safe. The search uses at most sixteen such contractions. At \(j=1\) the terminal condition is exactly \(|Ep-bA|\le bdpB\), a closed rational interval in \(p\).

The rank-eight enumeration visits \(1,5,14,53,222,217,6027,7726\) prefixes at the successive ranks from zero through seven. It finds three hits in the closed common band, including a third, more distant, right-hand terminal prime ending in 19261. Each side has a unique minimum.

## Replay and primality

Run `node six-seven-review-rank-eight.cjs` and compare its stdout with `six-seven-review-exact-results.json`. The script needs no external packages. It uses an Eratosthenes sieve through one million. Above that, trial division and failed strong probable-prime tests only rule out composite candidates. Each prime in each recorded terminal hit and seed neighbor is then certified using the complete factorizations of \(n-1\) and the individual Lucas witnesses supplied in the source and separate JSON. Recursive factors at most one million are checked against the small sieve. Thus no converse to a probable-prime test is assumed. All searches enumerate increasing odd factors and every arithmetic comparison uses integers.

At \(1/2\) the closest upper and lower witnesses through rank seven are precisely the nearest strict primes to \(1+1/(2\delta_6)\) after the closest six-prime upper witness, where \(\delta_6\) is its positive gap. The independent rank-eight result verifies the next such step. These finite classifications do not imply the greedy rule at higher ranks or decide the full-distribution derivative.
