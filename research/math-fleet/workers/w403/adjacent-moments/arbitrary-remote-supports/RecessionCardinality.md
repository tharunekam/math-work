# A cardinality bound for every unbounded collision family

Write \(m=|S|,\ n=|T|\), with distinct positive integer exponents on each side and \(W_1(S)=W_3(T)\). If \(m\ge7\cdot2^n\), every exponent on either side has an explicit upper bound depending only on \(m,n\). For odd \(m,n\) with \(n\le39\), the same conclusion holds for every \(m\). It applies with arbitrary spacings and unbounded initial height; at a fixed pair of cardinalities it reduces the question to a finite decision. The factorial comparison and the first assertion hold without either parity or adjacency.

Let \(D=m+n,\ N=2^m+2^n\), and \(C_*=\sum_{i=0}^m\binom mi i!+\sum_{i=0}^n\binom ni(3)_i\), where \((a)_i\) is the rising factorial. One sufficient upper bound on all exponents in each stated finite case is
\[
 D^{\lceil D/2\rceil}(N-1)\lceil\log_2 C_*\rceil .
\]
The [cluster argument](FourPositiveHeights.md) partitions the solutions into finitely many systems of integer relative subset-sum equations in the positive orthant. A bounded system has the displayed bound by Cramer's rule. An unbounded system through an actual solution has a nonzero integral recession direction with all velocities nonnegative, and moving along it preserves equality as a polynomial identity. The following argument excludes such a direction.

## Fixed and moving marks

Let \(k,j\) count the strictly positive ordinary and exceptional velocities. Let \(C,B\) be the fixed sets of sizes \(c=m-k,\ b=n-j\). Positivity forces \(k,j>0\); the [four-moving-mark and empty/singleton base exclusions](FourPositiveHeights.md) give \(j\ge5,\ b\ge2\). Also \(c\ge2\), since \(W_1(C)=W_3(B)>1\), and a one-mark ordinary value is never 1 modulo 3. The source and target share all occurring subset degrees; the exceptional side has at least \(j+1\) by taking partial sums in any order, so \(2^k\ge j+1\).

For \(o(a)=a/2^{v_2(a)}\), the constant and highest coefficients give
\[
 W_1(C)=W_3(B),\qquad o(k!)W_{k+1}(C)=o((j+2)!)W_{j+3}(B).
\]
By the [endpoint theorem](LogarithmicVelocityRank.md), \(k\ne j+2\) and \(\min(k+1,j+3)\) is a power of two. If \(j\ge5\), the degree count excludes \(k\le2\), and the power condition excludes \(k=4,5,6\). If \(k=3\), then \(W_4(C)\equiv W_1(C)\equiv1\bmod3\); the left top coefficient has exactly one factor of 3, while \((j+2)!\) has at least two. Thus \(k\ge7\).

This improves the velocity-rank bound for an *unbounded positive-orthant cell*. Take an extreme ray of its nonnegative recession cone, in the dual of the rank-\(r\) generator span. Its zero generator vectors span a hyperplane: otherwise a second independent direction annihilates the same zero vectors, and a sufficiently small positive or negative perturbation along it keeps all nonzero evaluations positive, contradicting extremality. Use the ray as the initial projection in the lexicographic proof of the endpoint theorem, with the remaining \(r-1\) basis lines taken in that hyperplane. Its first minimum is at least eight. For the total counts \(m',n'\) of nonzero generator vectors in the whole affine parameter space this yields \(2^{r+2}\le\min(m'+1,n'+3)\). General signed Laurent identities need only satisfy the earlier \(2^{r+1}\) bound.

## Comparing the two factorials

At base size \(c\), the normalized correction to the largest ordinary monomial is strictly below 2. Indeed the degree-\(i\) reciprocal correction is \(e_i(2^{-C})/c^{\underline i}\), where the superscript means falling factorial. Since \(\sum_{a\in C}2^{-a}<1\), the correction is bounded by \(\sum_{i=0}^c 1/(i!\,c^{\underline i})\). For \(c\ge2\) the \(i=1\) term is at most \(1/2\), and the \(i\ge2\) terms sum to \(<1/2\) since \(c^{\underline i}\ge2\). Consequently
\[
 {W_{k+1}(C)\over W_1(C)}>\tfrac12\binom mk .
\]
The numerator's positive expansion includes its full monomial \((k+1)_c2^{\sum C}\). On the exceptional side \(W_{j+3}(B)/W_3(B)\) is a positive weighted average of the coefficient ratios \((j+3)_i/(3)_i\), increasing with \(i\). Hence it is at most
\[
 {(j+3)_b\over(3)_b}={2(n+2)^{\underline j}\over(j+2)!}.
\]
Dividing the top equality by the common constant now proves the strict necessary bound
\[
 \boxed{\quad m^{\underline k}<4\,2^{v_2(k!)-v_2((j+2)!)}(n+2)^{\underline j}.\quad}
\]
The same comparison with \(W_{k+1}(C)\ge W_1(C)\) yields \(o(k!)\le 2(n+2)^{\underline j}/2^{v_2((j+2)!)}\), bounding the length of the search over \(k\).

Since \(m^{\underline k}\ge (m/k)^k k!\ge(m/e)^k\), we have \(m<2e\,4^{1/k}(n+2)^{j/k}\). The function \(x/\log_2(x+1)\) is increasing, \(2^k\ge j+1\), and \(j\le n-2\). Thus \(j/k\le(n-2)/\log_2(n-1)\). For \(n\ge7\), \((n-2)\log(1+3/(n-1))<3<2\log(n-1)\), so \((n-2)\log(n+2)\le n\log(n-1)\). In particular \((n+2)^{j/k}\le2^n\). Since \(e<11/4,\ 4^{1/k}\le4^{1/7}<5/4\), the bound above gives \(m<7\cdot2^n\).

## Exact low-order consequences

The checked integral inequalities give the following largest possible ordinary orders in any unbounded cell (0 means no pair of moving counts survives). These are upper bounds, irrespective of attainability.

| Exceptional cardinality | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 23 | 25 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Upper bound on ordinary cardinality | 0 | 9 | 10 | 16 | 26 | 49 | 74 | 157 | 311 | 698 | 1321 |

The independently completed [2,001-cardinality census](../leading-term/Cardinality2001.md) excludes those remaining pairs of odd cardinalities at all heights. Orders below five already have the effective bound in [FourPositiveHeights.md](FourPositiveHeights.md). For the odd \(n=27,29,31,33,35,37,39\), their respective largest permitted \(m\) are \(3112,6775,16587,28060,70373,163821,427193\). Every row with \(m>2001\) has \(k=7\). Since \(m\) is odd and both \(m,c=m-7\) must differ from 1 modulo 3 by their separate exact moment equalities, \(c\equiv2\bmod6\). It suffices to disprove \(W_1(C)=W_3(B)\) for \(1995\le c\le m_{\max}-7\). The fixed exceptional cardinalities range from 2 to 21; the verifier takes the maximum required upper endpoint independently for each \(b\). In particular it does not assume that \(c\) or \(b\) are odd, or that \(B\) contains an adjacent pair.

Two independent directed binary-prefix computations exhausted these base rectangles. The first processed 93,932 leading cases and 1,183,121 prefix nodes, the second 93,942 cases and 1,597,951 nodes. All frontiers closed. The small difference between leading counts comes from the independently proved outer bounds. Both use the [full prefix proof](../small-exceptional-orders/SmallExceptionalOrders.md) with the parity filter replaced by \(c\equiv2\bmod6\). Its comparison \(A_{b+2}/A_c>1\) follows from the required least exponent \(R\), with \(M=2^R\): \(A_{b+2}\ge1+1/((b+2)M)\), while \(A_c\le cM/(cM-2)\). Here \(c\ge1995,\ b+2\le23\), hence the strict ordering holds. The independent program retains eight known ordinary reciprocal degrees at fixed-point precision at least \(8H\); its remaining geometric error is at most \(1/(c^8(c-1))\) because \(i!\,c^{\underline i}\ge c^i\). It proves that a distant exceptional mark exceeds its prefix bound by \(1995\cdot1996/2>bH+\lceil\log_2((b+2)!)\rceil\) for every scanned \(b\). The primary and independent recursion limits are 65 and 70 respectively. No asserted absence depends on reaching either limit.

Thus, for every fixed odd ordinary order and every odd exceptional order up to 39, every numerical collision, if one exists, lies below the displayed finite height. [Independent base searches](verify-base-rectangles.cjs) · [All base rectangles and arithmetic receipts](base-rectangle-check.json). This statement covers both residual hypotheses in [the stock-accepted reduction](../registered-reduction-budget/reductions/oeis-a359795.R1.H2.R3.H1.R1.lean), which retain the adjacent-pair and odd-cardinality assumptions. It does not resolve either residual for arbitrary cardinalities. Original adjacent-support statement by @kamijyojapan; moment and triple predecessors by @RoaringRagnar, @YizhiJiao and @jknollm.

[Exact integral verifier](verify-recession-cardinality.cjs) · [Per-order results](recession-cardinality-check.json)
