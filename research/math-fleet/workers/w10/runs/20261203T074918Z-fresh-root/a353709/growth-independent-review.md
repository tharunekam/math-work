# Finite-prefix size and Hamming weight in A353709

For a nonempty prefix of length \(N\), let \(W_N\) be its largest binary popcount. For every index \(n\geq0\) and every \(N\geq1\), the greedy rule gives

\[
27a(n)\leq(n+2)^3,\qquad
\left\lceil\frac{\lfloor\log_2 N\rfloor}{3}\right\rceil
\leq W_N\leq\lfloor\log_2 N\rfloor.
\]

**Proof.** Identify each natural number with the set of positions of its binary ones. Every prefix is closed under taking subsets. Indeed, a strict submask of a newly chosen term is numerically smaller and is disjoint from both preceding terms, so it had to be used already. The seed terms 0 and 1 satisfy the same prefix property. This observation also appears in Air-crypto's pending reduction. The greedy rule makes all sequence values distinct. [Source and prior Lean interfaces](source-interfaces.md)

Fix \(n\geq2\), let \(x=a(n)>0\), and let \(A,B\) be the supports of the two preceding terms. They are disjoint, including at the initial pair (0,1). Let \(F_A\) and \(F_B\) be the families of all subsets of \(A,B\). Let \(F_C\) consist of all values smaller than \(x\) whose supports miss both \(A,B\). The first two families are contained in the earlier prefix by submask closure. Every value in the third is in that prefix by the greedy minimum property. The three families intersect pairwise precisely at zero. With \(p,q,r\) their respective sizes, their union has size \(p+q+r-2\), hence \(p+q+r\leq n+2\).

Every \(m<x\) determines three components with supports \(m\cap A\), \(m\cap B\), and the rest of its support. The rest, viewed as a natural number, is at most \(m<x\), so it belongs to \(F_C\). This map is injective, since union recovers \(m\). Thus \(x\leq pqr\). Arithmetic–geometric mean gives \(27x\leq(p+q+r)^3\leq(n+2)^3\). At indices 0 and 1, the bound reads \(0\leq8\) and \(27\leq27\). Even without AM–GM, each of the three families has size at most \(n\), giving \(a(n)\le n^3\) for \(n\ge2\).

Next set \(k=\lfloor\log_2 N\rfloor\) and \(m=2^k-1\). There are \(N\) distinct terms, so their maximum \(M\) satisfies \(M\geq N-1\geq m\). If \(M=m\), it has popcount \(k\). If \(M>m\), apply the preceding decomposition at an index of \(M\). The three component values have already appeared, and their supports are disjoint. Hence \(k\), the popcount of \(m\), is at most \(3W_N\). A seed maximum \(M\leq1\) gives the same inequality immediately. Finally, a term of maximal weight \(W_N\) forces its \(2^{W_N}\) distinct submasks into the prefix. Therefore \(2^{W_N}\leq N\), giving the upper bound.

The argument also shows that terms of each fixed bounded weight have density zero. For fixed \(h\), the first \(N\) positions contain at most \(\sum_{j=0}^{h}\binom{O(\log N)}j=O_h((1+\log N)^h)\) terms of weight at most \(h\), by the cubic size bound and injectivity.

**Power thresholds.** At the first crossing of a power \(2^b\), the new term equals that power. The two preceding terms are below the threshold, so \(2^b\) is available and disjoint from both. Inside the first \(b\) bit positions, the two preceding supports and their complement partition those positions. All subsets of each of these three blocks are earlier terms. This confirms the proposed power-threshold argument. Between crossings, the running maximum may be composite, as at zero-based index 11 where the new maximum is 40 after 32. The direct injection above proves the same cubic constant for every term.

These bounds show occurrence of unboundedly large popcounts. They do not locate any fixed prescribed set of low bit positions inside an observed term. The universal permutation theorem remains open in this argument.
