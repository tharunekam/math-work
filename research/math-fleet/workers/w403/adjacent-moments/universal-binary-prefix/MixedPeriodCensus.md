# Counting every phase of a mixed periodic support

The mixed-period exclusion holds through **width 21**. Take an odd mask \(0<a<2^{b-1}\) with odd binary population and a pair of consecutive occupied positions, for \(4\le b\le21\). Repeat its \(b\)-digit word any positive odd number \(m\) of times. Translate by any \(R\) such that all the exceptional exponents \(T\) lie in \([R,2R)\). Then \(W_3(T)\ne W_1(S)\) for every finite odd-cardinality ordinary support \(S\). The greatest index and cardinality of \(S\) are unrestricted. The finite certificate treats 515,432 possible words and proves the claim for every repetition count of each word.

There is also a computable condition at arbitrary width: positive cycle gain in (2) suffices for all sufficiently large repetition counts and every narrow translation. It includes cases in which the earlier sufficient inequality \(q>b\) fails. [Mixed-period setup, prefix and leading-term proof](https://github.com/tharunekam/math-work/blob/945ff4b5a8013a4dce04b69d538a4a60f7098368/research/math-fleet/workers/w403/adjacent-moments/universal-binary-prefix/MixedPeriodicSupports.md)

## Exact cycle population

Use the notation of the preceding proof. In particular \(B=2^b,\ U=B^2\), and the quadratic forced word is the 2-adic expansion of \(\delta=K/D\) with \(D>0\) odd and \((K,D)=1\). Put \(q=D/\gcd(D,U-1)=(B-1)/\gcd(B-1,3a^2)\). For \(D>1\) there are \(q\) stationary phases. They start by base-\(B\) position six. A phase is \(\phi=-s/D\), where \(s\in(-D,0)\) is the current signed digit state. The phase after one base-\(U\) digit satisfies \(U\phi'\equiv\phi\bmod1\). Its emitted digit is \(\lfloor U\phi'\rfloor\). The phases form a coset of \(q\) equally spaced points in \([0,1)\). For every point of this coset, \(\{q\phi\}=\{-q\delta\}=:\xi\), since \(U\equiv1\bmod(D/q)\). Here braces denote fractional part.

For any \(0\le y<1\) exactly \((q-1)/2+\lfloor 2y\rfloor\) of the numbers \((j+y)/q\), \(0\le j<q\), belong to the upper half of the unit interval. Doubling the coset replaces \(y\) by \(\{2y\}\), since \(q\) is odd. Thus over all \(2b\) positions the number of ones in one complete stationary cycle is
\[
 C=b(q-1)+\operatorname{pc}(e),\qquad
 e=\bigl(-q(U-1)K/D\bigr)\bmod (U-1). \tag{1}
\]
The integer \(e=(U-1)\xi=\lfloor U\xi\rfloor\) supplies exactly the extra bits in that count. If \(D=1\), the stationary state is zero or \(-1\), giving \(C=0\) or \(2b\) respectively and \(q=1\).

Let \(n_0=\operatorname{pc}(a)\), \(p=\operatorname{pc}((3a\bmod B)+\lfloor3a/B\rfloor)\), and \(d=n_0-p\). The surplus \(\lambda_m\) counts the full linear ordinary word and the first \(bm\) quadratic bits, less the exceptional cardinality. The earlier sum comparison proves exclusion for \(|T|\ge5\) as soon as \(\lambda_m\ge3b\). For \(m\ge6\) its increase over \(2q\) repetitions is exactly
\[
 G=C-2qd. \tag{2}
\]
Every one of the finitely many phases tends to positive infinite surplus if \(G>0\).

## Controlling incomplete cycles

In any segment of \(h<q\) base-\(U\) digits, their high \(b\)-bit halves are distinct. Indeed the phases form part of a coset with spacing \(1/q\ge1/B\), so their \(\lfloor B\phi\rfloor\) differ. The low halves are distinct by the same argument applied to \(\{B\phi\}\); multiplication by \(B\) preserves equal spacing.

Let \(L_b(h)\) be the sum of the \(h\) smallest populations among all \(2^b\) binary words of length \(b\). It is obtained from \(\binom bi\) copies of \(i=0,\ldots,b\), taken in increasing order. The gain over this partial cycle is therefore at least \(2L_b(h)-2dh\). For
\[
 J(t)=\min_{t\le h<q}\bigl(2L_b(h)-2dh\bigr)
\]
the computation takes all available negative marginal weights \(i-d\) and then enough remaining weights to attain \(h\ge t\). At most \(q-1\) weights are taken. An unpaired base-\(B\) digit costs at most \(\max(d,0)\).

The prior all-narrow theorem settles \(3\le m n_0\le10{,}000{,}001\). Let \(m_0=\lfloor10{,}000{,}001/n_0\rfloor+1\), \(v=\lfloor(m_0-6)/(2q)\rfloor\), and \(t=\lfloor(m_0-6)/2\rfloor\bmod q\). For *every* \(m\ge m_0\), when \(G>0\),
\[
 \lambda_m\ge
 \lambda_6+vG+\min(J(t), G+J(0))-\max(d,0). \tag{3}
\]
There are either exactly \(v\) whole cycles followed by at least \(t\) paired digits, or at least \(v+1\) whole cycles. Formula (3) is at least \(3b\) for 514,628 masks. [Prior finite-cardinality theorem](https://github.com/tharunekam/math-work/blob/9d587bb265e0f3e9732af5b1f9f7b123078a4305/research/math-fleet/workers/w403/adjacent-moments/leading-term/NarrowTenMillion.md)

## Exact remaining phases

The other 804 masks have width 20 or 21. The verifier computes arbitrary prefix surplus without enumerating a million digits. After the six initial digits write \(z=-s\). Put \(w=(1-U)z\bmod D\). Because \(D\mid(U-1)^2\), the \(j\)-th subsequent phase for \(j\ge1\) is \(\{(z+jw)/D\}\). A bit in fractional position \(k\) of this phase is
\[
 \left\lfloor 2^k(z+jw)/D\right\rfloor
 -2\left\lfloor 2^{k-1}(z+jw)/D\right\rfloor .
\]
Summing over a segment and \(1\le k\le2b\) counts all its ones. Whole periods use (1). If there is a final unpaired base-\(B\) digit, take the low \(b\) bits of the next base-\(U\) digit.

Each arithmetic-progression floor sum uses Euclidean division. For nonnegative \(a,c\), reduce their integer quotients out of \(\sum_{i=0}^{n-1}\lfloor(ai+c)/d\rfloor\). With \(0\le a,c<d\), put \(y=\lfloor(an+c)/d\rfloor,\ r=(an+c)\bmod d\). Counting pairs \((i,j)\) with \(1\le j\le(ai+c)/d\) gives the same sum as \(\sum_{k=0}^{y-1}\lfloor(dk+r)/a\rfloor\), provided \(y>0\). Indeed at level \(j\) the number of indices is \(n-\lceil(dj-c)/a\rceil\). This reduces the denominator until the sum vanishes.

One exact evaluation at \(m\) proves a whole interval: \(\lambda_{m+1}-\lambda_m\ge-d\), as the new quadratic digit has nonnegative population. Starting from \(m_0\), the verifier advances past as many consecutive values as the current excess over \(3b\) guarantees. When \(d\le0\) the surplus is nondecreasing. Otherwise it checks the next uncovered value and continues until it has covered \([m_0,m_0+2q)\). By (2), every later value follows from this single complete period. Across the 804 masks the verifier needed 5,917 exact checkpoints, with a maximum of 41 for one mask. No interpolation or floating-point logarithms enter the computation.

Run `node verify_mixed_period_census.js` to reproduce the JSON. The program also compares its floor sums and cycle counts with independent, sequential, least-significant-bit state updates at 14,876 prefixes drawn from every eligible mask through width 13. All recurrence states, rational coefficients and floor sums use integer arithmetic. The result is an arithmetic theorem with executable evidence. The full registered adjacent-support statement remains open. [Registered statement and original credits](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)
