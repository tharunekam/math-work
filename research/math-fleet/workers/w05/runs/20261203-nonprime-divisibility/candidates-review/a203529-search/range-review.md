# A203529 valuation ranges and independent checks

The exact registered numerator is the product of the sums of distinct-index pairs in the first \(n\) positive nonprimes. For a prime power \(q\), let \(P_q\) count those pairs divisible by \(q\), and let \(D_q=\sum_{i=0}^{n-1}\lfloor i/q\rfloor\). The original claim needs \(\sum_{r\ge1}(P_{p^r}-D_{p^r})\ge0\) for each prime \(p\). The merged reduction uses the stronger nonnegativity of the individual differences. The distinction matters except when \(p^2>2M\), where \(M=c_n\), because in that case all higher powers contribute zero to both products. The binary valuation proof is undergoing separate review by another reviewer and is outside this note.

## Checks of the elementary and logarithmic arguments

The complementary-class identity in the existing [capacity note](residue-lemma.md) follows by subtracting \(kn-qk(k+1)/2\), where \(k=\lfloor n/q\rfloor\), from the pair count. A nonself opposite pair with occupancies \(A,B\) leaves surplus \((A-k)(B-k)+k\). For a self-opposite class with occupancy \(A\), the surplus is \((A-k)(A-k-1)/2\), including when \(A<k\). These identities verify the residue-cap claim and its rounding conventions. This is an arithmetic recheck of work by the present reviewer.

The separate residue audit's proof for every odd modulus \(q\ge t=\pi(M)\) is correct. When \(D_q\ne0\), one has \(M<(k+2)q\), so occupancies are at most \(k+2\). Only a bin with \(k+2\) entries needs additional analysis. Such a bin forces every ambient class in \([1,M]\) to have at least \(k+1\) entries. In a progression of odd step at least \(\lceil k/2\rceil\) of them are even and composite, except for the progression containing \(2\). If that progression is the opposite bin at \(q\ge5\), it starts earlier than the competing bin \(q-2\), has at least \(k+2\) ambient entries, and retains at least \(\lceil k/2\rceil\) even entries after deleting \(2\). At \(q=3\) the competing residue \(1\) cannot fill \(k+2\) ambient positions: with \(k\ge1\) it would contain the prime \(7\) among its first three positions. The resulting surplus \(2B-k\) is nonnegative.

The fixed-modulus asymptotic in the residue audit is also valid. The prime-count deficit profile after centering is \(t(1/q-\mathbf 1_{(a,q)=1}/\varphi(q))+o(t)\). It is invariant under negation. Its squared sum is \(t^2(1/\varphi(q)-1/q)\), and removing self-pairs changes the formula by \(O(n)\). Siegel–Walfisz gives a sufficiently strong uniform error for \(q\) bounded by a fixed power of \(\log M\). For \(p\le(\log M)^A\), the first-power surplus then dominates all denominator contributions above \(q>(\log M)^{2A+4}\). This proves eventually nonnegative *full* prime valuations throughout that logarithmic range. It supplies no explicit threshold covering the unsearched finite interval.

## A stronger elementary upper range

The capacity estimate actually reaches below \(t\). Put \(g=\gcd(2,q)\), \(r=n\bmod q\), and \(U=\lceil M/q\rceil\). Centering the occupancies at \(U\) gives \(2P_q\ge2Un-qU^2-gU\), and the exact denominator is \(2D_q=n^2/q-n+r(1-r/q)\). Since \(0\le qU-n<t+q\), the difference satisfies
\[
 2(P_q-D_q)\ \ge\
 n-\frac{t^2}{q}-2t-\frac54q-\frac{2(n+t)}q-2 .
\]
This holds for every subset of \(n\) distinct integers in \([1,n+t]\), without hypotheses on omitted residues.

One explicit consequence is \(P_q\ge D_q\) whenever \(n\ge32,\ t\le n/8,\ 8\le q\le t,\ q\ge4t^2/n\). Indeed the last display is bounded below by \(n/16-2\). The terms \(t^2/q,\,2t,\,5q/4,\,2(n+t)/q\) are respectively at most \(n/4,n/4,5n/32,9n/32\). Together with the odd-\(q\ge t\) proof this covers every odd \(q\ge\max(8,\lceil4t^2/n\rceil)\) under those numerical hypotheses.

Asymptotically, for each fixed \(\epsilon>0\), every odd \(q\ge(1+\epsilon)t^2/n\) passes uniformly for large \(n\). Use the preceding odd-modulus result if \(q\ge t\). Between \((1+\epsilon)t^2/n\) and \(t\), the principal positive remainder \(n-t^2/q\) is at least \(\epsilon n/(1+\epsilon)\). All remaining errors are \(o(n)\) by the ordinary prime number theorem, since \(t=o(n)\) and \(t^2/n\to\infty\). All odd primes in this range pass at every power. Here \(t^2/n\sim n/\log^2 n\).

## Uncovered region

The exact finite checks verify all \(n\le100000\), including every prime power with \(D_q>0\). The two direct implementations agree through \(5000\), and the larger sweep checked 512,971,848 prime-power inequalities. For \(n>100000\) the unconditional elementary tests above apply with the actual computable \(t=\pi(c_n)\). For large \(n\), combining the logarithmic and upper ranges leaves odd primes between \((\log M)^A\) and \((1+\epsilon)t^2/n\), for fixed \(A,\epsilon\). Results with unspecified asymptotic thresholds do not bridge the finite gap. The full theorem remains open.
