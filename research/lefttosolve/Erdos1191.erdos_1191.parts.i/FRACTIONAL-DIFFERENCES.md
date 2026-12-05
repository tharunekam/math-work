# The dyadic caps survive every individual difference bound in a first-moment relaxation

For a strictly increasing sequence \(b\) of positive integers, let \(r_b(d)\) count all pairs of terms whose positive difference equals the integer \(d\). There exists a probability distribution on sequences for which all three statements hold.

- Each sequence satisfies \(b_{2^k}\le400k\,4^k\) for every \(k\ge1\).
- For every fixed \(d\ge1\), \(\mathbb E r_b(d)\le 12/25<1\).
- Every sequence in the support has a repeated positive difference among its first 17 terms.

Thus even the entire family of individual Sidon bounds \(r_b(d)\le1\) is compatible with the critical nested caps **when the bounds are imposed in expectation**. The distribution simultaneously satisfies the corresponding expectation bounds at all finite prefixes. This is an obstruction to a linear relaxation, not a Sidon construction.

## Construction and verification

Put \(g_j=j\lceil\log(j+1)\rceil\) and \(a_n=\sum_{j=1}^n g_j\). As in the cumulative-difference calculation, the number \(P_a(H)\) of pairs with positive gap at most \(H\) is at most \(6H\), for every real \(H\ge0\). For completeness, if \(H\ge3\), the pairs with smaller index \(n\le\sqrt H\) have index gap \(k\le\sqrt{2H}\), giving at most \(\sqrt2H\) possibilities. For \(n>\sqrt H\), the gap is at least \(kn\log n\), so \(n\le H\) and \(k\le2H/(n\log H)\). Their total is at most \(2H(1+\log H)/\log H\le4H\). Smaller \(H\) gives zero pairs, since \(a_2-a_1=4\) is the smallest gap.

Choose one uniform real \(s\in[1,2]\) and set \(b_n=\lfloor100s\,a_n\rfloor\). These integers are strictly increasing. For \(n=2^k\) and all \(j\le n\), \(\lceil\log(j+1)\rceil\le k+1\), so \(a_n\le (k+1)n^2\le2k4^k\) for \(k\ge1\). This proves the dyadic caps for every outcome.

Fix \(d\ge3\). If a pair with original difference \(h=a_j-a_i\) has \(b_j-b_i=d\), then \(|100s h-d|<1\). In particular \((d-1)/200<h<(d+1)/100\), and this pair has probability at most \(2/(100h)<4/(d-1)\) of realizing \(d\). Counting all eligible pairs gives
\[
 \mathbb E r_b(d)\le\frac4{d-1}P_a((d+1)/100)
 \le\frac{24}{100}\frac{d+1}{d-1}\le\frac{12}{25}.
\]
For \(d\le2\) the gap is too short.

The three original pairs of index endpoints \((3,7),(7,9),(16,17)\) all have length 51. The values at those indices are \(11,62,113,386,437\), respectively. Under the dilation and rounding, every resulting length equals either \(\lfloor5100s\rfloor\) or \(\lceil5100s\rceil\). Thus two of the three lengths coincide for every \(s\). This check only uses \(g_j=2j\) on \(2\le j\le6\) and \(g_j=3j\) on \(7\le j\le17\).

## Finite consequence

For each finite prefix, this single distribution induces a finite convex combination of deterministic integer sequences satisfying every applicable dyadic cap. If only the averaged inequalities \(\mathbb E r_b(d)\le1\) are required, the combination passes all of them simultaneously. By linearity it passes any nonnegative weighted sum of these inequalities. Masking pairs by any length-independent or length-dependent restriction on their indices only reduces each count.

The three repeated base gaps show what the relaxation loses. The offending difference depends on the dilation: each sequence has a collision, while the expected multiplicity at every fixed difference is less than one. A proof using the joint incompatibility of difference assignments, or constraints conditional on a chosen pair, is outside this obstruction. It neither proves nor disproves the universal dyadic-cap conjecture for genuine Sidon sequences.
