# Variable-width triangular extensions for A087597

Write \(T_i=i(i+1)/2\), and write \(D(m)\) for the natural number obtained by reading consecutive absolute decimal-digit differences. For a one-digit input the result is zero. Equal adjacent digits give zero edges, including leading zero edges that disappear when the digit string is read as a number. There is no wraparound. A simultaneous solution has \(m=T_i\) and \(d=D(m)=T_j\), equivalently \(x^2=8m+1\) and \(y^2=8d+1\) for positive odd \(x,y\). The registered root asks for infinitely many such \(m\). [OEIS A087597](https://oeis.org/A087597) · [Problem brief](https://lefttosolve.com/p/oeis-a087597/agent.txt)

## A transfer with exact endpoints

Let \(m>0\), let \(w\) be its decimal width, and put \(q=10^w\). For each odd positive multiplier \(r\), set \(H_r(m)=(r^2(8m+1)-1)/8\). If \(m=T_i\), then \(H_r(m)=T_{(rx-1)/2}\). A pair of multipliers \(r,R\) therefore transfers a solution whenever
\[
D(H_r(m))=H_R(D(m)).
\]
The width is recomputed after every success. A word class invariant under at least one strictly increasing transfer at each member, containing one simultaneous triangular seed, would prove infinitude by induction.

A choice \(r=q+s\), \(R=q+t\), \(s,t\in\{-1,1\}\), fails locally when \(w\ge3\). Modulo \(q\), the input changes by \(s q/4\). Number digit positions from zero at the units end. The digit of \(m\) at position \(w-2\) changes by five modulo ten, and digit \(w-3\) remains fixed. Thus the difference digit at \(w-3\) changes parity. The corresponding digit of \(H_R(d)\) remains fixed since its change is divisible by \(10^{w-2}\). The same local argument holds when the width used for \(q\) gives at least \(w-1\) original digits of \(m\). In the opposite regime of very long padding, with \(s=1\) and \(m\) fixed, the leading digits of the inserted suffix are 1250. The coefficient contributed beyond \(D(m)\) at scale \(q^2\) is \(|(m\bmod10)-1|/10+0.0135\), because the next three differences are 1,3,5. It cannot equal the \(1/8\) required by the proposed output multiplier.

To retain the low word exactly, use \(r=4u q+s\), \(R=4v q+t\) for positive integers \(u,v\). Put \(X=8m+1\) and \(Y=8d+1\); the word calculation below does not require these to be squares. We have
\[
H_r(m)=2u^2Xq^2+suXq+m=Pq^2+Bq+m,
\quad P=2u^2X+k,\quad B=suX-kq,\quad k=\lfloor suX/q\rfloor,
\]
and \(H_R(d)=P'q^2+B'q+d\) with \(P'=2v^2Y+\ell\), \(B'=tvY-\ell q\), \(\ell=\lfloor tvY/q\rfloor\). Both middle blocks lie in \([0,q)\).

For a block \(B\) of exactly \(w\) digits including leading zeroes, let \(D_w(B)\) read its \(w-1\) internal difference digits. Write \(B_0\) for its units digit and \(B_{w-1}\) for its padded leading digit. The possible transfer holds **if and only if** these three conditions hold:
\[
\begin{aligned}
B_0&=\operatorname{lead}(m),\\
D_w(B)+\tfrac q{10}|(P\bmod10)-B_{w-1}|&=B',\\
D(P)&=P'.
\end{aligned}
\]
Indeed the low block of the complete derivative consists of the seam from \(B\) to \(m\) followed by the \(w-1\) internal differences of \(m\). Its required value \(d<q/10\) forces the seam to vanish. The middle block consists of the other seam followed by the internal differences of \(B\). Every remaining edge belongs to \(P\). This proves sufficiency as well as necessity.

## Finite decision procedure for this move

For fixed \(u,v,s,t\), the word conditions above are recognized by a finite digit-carry automaton, regardless of input length. Enumerate possible \(k,\ell\) using \(X<8q\) and \(Y<4q/5\). For each pair, read the digits of \(m\) from units to leading digit. Multiplication by \(16u^2\) with initial carry \(2u^2+k\) produces the digits of \(P\). Multiplication by \(8su\) with initial carry \(su\) produces the low \(w\) digits of \(B\) and final carry \(k\). Given the next input digit, the preceding digit of \(d\) is now known. The same operation with \(16v^2,2v^2+\ell\) and \(8tv,tv\) gives target digits of \(P',B'\). At each step compare both derivative digits, retaining the two new carries, the target carries, previous digits, and the units digits needed for the seams. All multipliers and initial carries are bounded constants at fixed parameters.

At termination the input's leading digit must be nonzero. Check both seams and the two guessed quotients. If the current top input position is \(w-1\), the digits of \(P\) from this position upwards represent \(10c+p\), where \(c>0\) is its remaining carry and \(p\) its current top-position digit. Thus the remaining exact high comparison is \(D(10c+p)\) equal to the remaining carry in \(P'\). Positivity of \(c\) follows from \(m\ge q/10\) and \(P\ge16u^2(q/10)+2u^2-8u\ge q\) for \(u\ge1, q\ge10\). Finite graph reachability therefore covers every permitted decimal width, including one. Reverse exploration from accepting states recovers all words; a cycle on a productive predecessor path would instead produce unbounded lengths.

The implementation explored **158,107** reachable states over \(1\le u,v\le6\), four sign choices and all allowable carries. There was one accepting word over all widths, **7**, reached at \(u=1,v=2,s=t=1\). Its input extension is 11,977, with \(D(11{,}977)=820=H_{81}(0)\). Seven is not triangular, and the graph has no productive cycle. Consequently these 36 pairs of scale coefficients cannot produce an inductive solution for the full root. This is an ordinary finite-state computation. [Program](quadruple_scale_words.py) · [Output for all 36 pairs](quadruple_scale_words.txt)

For comparison, without requiring a fixed output multiplier, a bounded input test gave the transfer \(3\mapsto7{,}812{,}187{,}503=T_{124997}\), with \(D=171{,}171{,}253=T_{18502}\). Here \(q=10^4\) and the input multiplier is \(5q-1=49{,}999\). This is a finite transfer between two solutions. It supplies no induction step for its output. A separate finite test over general input words records the full numerical scope in its source. [Seed extension test](extension_check.py) · [General word test](word_transfer_scan.cpp) · [General word test output](word_transfer_scan.txt)

## A coupled extension with three digit tracks

One can also take \(x'=4u q y+s x\) and \(y'=4v q x+t y\). If a centered root is negative one uses its absolute value in the triangular index. Retain \(Z=xy\) as a signed third track before taking those absolute values. The proposed numbers and the next product obey the exact identities
\[
\begin{aligned}
m'&=2u^2Yq^2+suZq+m,\\
d'&=2v^2Xq^2+tvZq+d,\\
Z'&=16uvZq^2+4(utY+vsX)q+stZ.
\end{aligned}
\]
This makes each next word computable by constant multiplications, additions and shifts in the current three numbers. Start with actual centered roots so that \(Z^2=XY\) already holds. Each transfer propagates the identity algebraically. The same three seam tests apply after replacing the high and middle block expressions with these coupled expressions (when the high block is positive). A certificate would consist of a triangular seed, a class of three-track words stable under the chosen transfers, a proof that its members pass both seams and the high comparison, and growth along every chosen step. No such class or unbounded orbit has been established here. This remains a possible construction outside the scalar computation.

## Retrieved earlier work

The two W07 Lean files and their prior receipt were recovered exactly from the pinned research repository. Their byte counts, SHA-256 digests and Git blobs are recorded in the local retrieval index. W07's receipt declares separately that the official OMA checker was not invoked and the infinitude theorem was not proved. The first helper proves a terminating-endpoint obstruction for the registered digit operation copied into a standalone namespace. The second checks cyclic numerators and period factors for denominator 11. The earlier multiscale proof is included at its manifest digest. The variable-width moves here are not consequences of those kernel checks; this review did not run Lean. [Retrieved files](pinned-w07/retrieval.json) · [Earlier multiscale argument](pinned-w07/review/multiscale-proof.md)

## The crossed high block and its root constraints

For positive centered roots, \(0<Z/q<3\), since \(X<8q\) and \(Y<4q/5\). With
\[
 k_0=\lfloor suZ/q\rfloor,\qquad e=\lfloor tvZ/q\rfloor,
\]
the high equality specializes to
\[
 D(16u^2D(m)+2u^2+k_0)=16v^2m+2v^2+e.
\]
It is independent of the internal digits of \(Z\) once both quotients are specified. The high-word program enumerates compatible quotient pairs by partitioning \((0,3)\) at the multiples of \(1/u\) and \(1/v\), including the division points themselves. Given the last two input digits, it computes the first digit of \(P\) and the first required digit of \(P'\). Each further input digit supplies the next digit of \(D(m)\) and hence the next digit of \(P\); the difference of the two most recent digits of \(P\) must match the stored digit of \(P'\). Termination flushes both carries. The allowed leading digit must equal \(suZ\bmod10\); the possible units digits of \(Z\) are restricted by \(Z^2=XY\bmod10\), with both \(X,Y\) odd squares modulo ten. These are necessary conditions on a crossed transfer.

Some accepted high words belong to cycles. The first word reaching an accepting state need not be the only one. To filter **all paths**, take any decimal prefix \(A\) of length \(j\), without leading zero, on a path traced backwards from an accepting endpoint. The leading internal differences form \(D(A)\), padded on the left to \(j-1\) places. For any completion we have
\[
 \frac{64A D(A)}{10^{2j}} < \frac{Z^2}{q^2}
 < \frac{64(A+1)(D(A)+1)}{10^{2j}} .
\]
Indeed \(8m+1\) lies strictly between \(8Aq/10^j\) and \(8(A+1)q/10^j\); apply the same estimate to \(8d+1\) with its implied initial zero. Intersect this interval with the square of the nonnegative interval allowed by the two quotients, keeping quotient endpoints when necessary. If they are disjoint every continuation fails. Short complete paths can be tested directly by integer square roots, exact quotients, and both transformed numbers.

| \((u,v)\) | Reachable states in high check | Accepting states or one-digit words, before prefix test | Complete transfers after tests |
| --- | ---: | ---: | ---: |
| (3,1) | 28,793 | 0 | 0 |
| (4,1) | 27,427 | 0 | 0 |
| (7,1) | 92,189 | 2 | 0 |
| (13,1) | 590,267 | 16 | 0 |

Seven of the last parameter pair's sign/quotient rows had productive cycles. In all four parameter cases every backward path was either completely checked or excluded within seven leading digits; each stored unresolved-prefix list is empty. These computations cover all widths for the four listed pairs. [High-block program](crossed_high_words.py) · [Full endpoint results](crossed_high_words.json)

The separate direct test used the 64 exact simultaneous seeds with \(0\le i\le200000\), \(1\le u\le4096\), and widths offset by \(-1,0,1\) where positive. For a triangular output it tested all possible positive \(v\) by exact divisibility. There were 1,540,094 increasing input transfers, 40 triangular outputs and one exact crossed transfer. For \(m=1,q=10,(u,v)=(573,25),s=t=-1\), it gives \(m'=65{,}648{,}611\), \(x'=22{,}917\), \(y'=2{,}999\). The next same-parameter step fails. [Direct transfer program](crossed_extensions.py) · [Results and all finite hits](crossed_extensions.json)

## An elementary bound for every exponent in the resonant subfamily

The following result is stated directly for \(u=5^a, v=2^{a-4}, a\ge4\). It holds independently of any argument selecting this subfamily. Fix one positive simultaneous triangular input \(m\). A crossed transfer using these \(u,v\), with either sign in each coordinate, **cannot occur** whenever
\[
 625\big(5^{\lfloor a/3\rfloor+1}-27\big)>20X+48,\qquad X=8m+1.
\]
Thus the full successor set for one specified seed in this subfamily is computable by a finite integer calculation.

To prove the bound, abbreviate \(K=\lfloor s5^aZ/q\rfloor\), \(J=\lfloor t2^{a-4}Z/q\rfloor\). The high blocks must satisfy
\[
 P=2\cdot25^aY+K,\qquad D(P)=2\cdot4^{a-4}X+J.
\]
If \(P\) has \(N\) digits and leading digit \(h\), telescoping the expansion of \(10P-P\) gives \(|9P-h10^N|\le10D(P)+9\). Consequently
\[
 |18Y25^a-h10^N|
 \le9|K|+10D(P)+9
 \le 27\cdot5^a+20X4^{a-4}+30\cdot2^{a-4}+18
 \le 5^a\left(27+\frac{20X+48}{625}\right).
\]
For the middle inequality use \(Z/q<3\), so \(|K|\le3\cdot5^a+1\) and \(J\le3\cdot2^{a-4}\). The integer on the left is nonzero: \(18Y25^a\) has 2-adic valuation exactly one and \(h10^N\) has valuation at least \(N\ge2\). It is divisible by \(5^{\min(2a,N)}\). Since \(P\ge25^a\) and \(25^3>10^4\), its width satisfies \(N\ge a+\lfloor a/3\rfloor+1\). This lower bound is at most \(2a\). The resulting lower bound for the absolute value contradicts the displayed upper bound under the stated cutoff condition.

For every such coefficient pair the low block seam forces the input to start with 5: the units digit of \(s5^a Z\) is 5 for odd \(Z\). The zero input also fails this seam when padded to a single zero digit. Among the 64 simultaneous triangular seeds obtained by enumerating \(0\le i\le200000\), seven begin with 5. Their first excluded exponents by the cutoff are 6, 9, 9, 15, 15, 24 and 33 in increasing order of the seeds. Testing all four signs and every smaller \(a\ge4\) uses 332 checks and yields no successor. The explicit cutoff proves coverage of the entire exponent tail for each of these seeds. This leaves other seeds and other transfers open. [Cutoff and exact enumeration](resonant_successors.py) · [Per-seed results](resonant_successors.json)
