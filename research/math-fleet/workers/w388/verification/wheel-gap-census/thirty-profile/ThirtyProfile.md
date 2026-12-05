# Equality after adding 29 primes forces a large divisor of the new width

Write \(N=Y(x)\), \(d=N+1\). Suppose \(z\ge x\ge31\) and that \((x,z]\) contains at least 29 primes. Then
\[
    Y(z)\ge N+136,\qquad
    N+137<446185740\ \Longrightarrow\ Y(z)\ge N+138 .
\]
More generally, equality \(Y(z)=N+136\) forces \(s=Y(z)+1=N+137\) to be divisible by \(223092870=2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\), with \(s\bmod31\notin\{6,7,24,25\}\). If \(x\ge37\), it also forces \(s\bmod37\notin\{6,31\}\).

## Why a tight bilateral increment produces two narrow tuples

For \(k=m+1\), let \(H=H(k)\) be the minimum admissible \(k\)-tuple diameter and \(Q=\prod_{p\le2k}p\). The phase value \(C_m(d)\) equals \(H\) precisely when there are normalized minimizing tuples \(L=\{0=\ell_1<\cdots<\ell_k=H\}\) and \(R=\{0=r_1<\cdots<r_k=H\}\) such that
\[
   \ell_i+r_{k+1-i}\le H\quad(1\le i\le k),\qquad
   -L\ \cup\ (d+R)\text{ omits a residue at every prime}.
\]
In one direction take the first \(k\) neighbors on both sides of a minimizing translation. The endpoint splits force both spans to be exactly \(H\). In the converse direction, CRT makes the displayed union a subset of a single translated unit wheel; primes above \(2k\) automatically miss a class. The actual first \(k\) neighbor distances on each side can only be shorter than the displayed witnesses. One also gets \(\min_{d\ {\rm even}} C_m(d)=H\) exactly for every \(m\): take any shortest \(L\), put \(R=H-L\), and \(d\equiv-H\bmod Q\).

For \(k=30\), the genuine optimizer at \(x\) covers the interior \([1,N]\), and 0 and \(d\) miss every old row. Distances from either endpoint that survive the old rows are all even. On \([0,136]\) their supersets after only the old rows at \(2,3,5,7,11,13,17\) are obtained by the following finite enumeration. Start with all 69 even positions. At each odd prime delete one residue other than zero; discard a branch whenever it has fewer than 30 positions. The surviving branch counts are \(2,8,48,133,14,2\). The two final sets \(A,B\) are the explicit 30-element lists in the certificate. Both end at 136 and \(B=136-A\). Both omit a class at every prime through 30. This also independently verifies the classical value \(H(30)=136\), with the complete normalized minimizing pair. The size and a published optimal witness are available in the Engelsma–Sutherland database. [Narrow admissible tuples](https://math.mit.edu/~primegaps/)

The first 136 outward sites on one flank have at most 29 survivors. Indeed any larger set would survive in \([0,136]\), hence would coincide with \(A\) or \(B\), which both include distance 136. The endpoint at distance 136 is outside those 136 sites. Assign one fresh prime to each survivor to get \(Y(z)\ge N+136\).

Suppose equality holds. The first 137 outward sites on either flank must contain at least 30 survivors of **all** old primes. Otherwise 29 fresh primes extend the old cover by 137. It follows that the full old survivor sets in \([0,136]\) on both flanks are exactly \(A\) or \(B\). For same orientations the maximum of \(\ell_i+r_{31-i}\) is 142; in opposite orientations it is 136. In the former case the first \(\ell_i\) sites on the left and \(r_{31-i}\) on the right contain at most \(i-1+(30-i)=29\) survivors. The resulting extension of length 142 contradicts equality. Thus the flanks are reflections.

## Arithmetic conditions and exact finite phase count

The two physical survivor sets therefore form two translates of the same tuple at separation \(s=d+136\), up to a global reflection/translation. They omit the old row at every prime \(p\le x\). If \(M_p\) is the set of residues missed by \(A\bmod p\), this requires \(s\bmod p\in M_p-M_p\). Reflection replaces \(M_p\) by \(136-M_p\), leaving its difference set unchanged. Direct enumeration gives these full conditions on the two translated tuples:

| Old prime | Allowed residues of \(s\) |
|---|---|
| Each prime through 23 | Zero |
| 31 | Every residue except \(6,7,24,25\) |
| 37 | Every residue except \(6,31\) |
| 29 and each prime from 41 through 59 | All residues |

The first candidate \(s=223092870\) is 6 modulo 31. The second multiple \(446185740\) is 12 modulo 31 and 2 modulo 37. Since \(s>0\), the first necessary threshold follows with \(x\ge31\). Both global widths are odd because the old row at two misses both endpoints. Thus once equality at 136 is excluded, the gain is at least 138. This proof uses only actual old rows through 31 for the threshold, even though the complete finite-phase classification uses all primes through 59.

For the small wheel \(Q=\prod_{p\le60}p\), exactly \(7,100,809,439,535\) of its \(961,380,175,077,106,319,535\) even separations give \(C_{29}(d)=136\). The smallest such nonnegative separation is \(446,185,604\). These are exact counts of residue classes. The argument imposes a necessary condition on the true \(Y\) and assumes no distribution of its values among those classes. For example, it forbids consecutive tight 29-prime blocks once the old cutoff includes 23: two such blocks would make both of their terminal widths plus one multiples of \(223092870\), although the widths differ by 136.

The Python certificate enumerates the entire small-prime search and compares the two ways of computing every residue restriction. A separate JavaScript reconstruction used normalized subset masks and CRT intersections and found the same counts. The accompanying core-only Lean source proves the finite classification and residue calculation, subject to the separately recorded kernel result. The deduction for the canonical \(Y\) above is a mathematical proof on paper. No full Erdős 687(i) acceptance is asserted.
