# An exact mixed-difference test for the degree in MO259173

Let \(m\ge1\), \(R=\mathbb Z/m\mathbb Z\), \(n\ge0\), \(b=m-1\), and \(f:R^n\to R\). For a point \(u\) and a set \(T\) of bits in \(I=\{1,\ldots,n\}\times\{1,\ldots,b\}\), write \(w_i(T)\) for the number of selected bits in block \(i\). Set \(g_u(T)=f(u+w(T))\), reducing the counts coordinatewise in \(R\).

In the Lean source, \(\operatorname{Rep}_d(g)\) means that \(g\) counts, modulo \(m\), the true predicates from a finite indexed family. Each predicate can depend on a designated set of at most \(d\) bits. Repeated predicates are allowed. The formal degree \(D(f)\) is the least natural \(d\) for which \(\operatorname{Rep}_d(g_u)\) holds at every anchor \(u\). The family may vary with \(u\). [Immutable definitions of the family and its weight](https://github.com/tharunekam/math-work/blob/2ba55674955b548022624f0a9acd43b1306b30af/archive_oma_fork_main/research/math-fleet/workers/w05/runs/20261202T031846Z-mo259173-full/FullClassification.lean#L325-L351) · [Immutable definitions of expansion, anchored bound and degree](https://github.com/tharunekam/math-work/blob/2ba55674955b548022624f0a9acd43b1306b30af/archive_oma_fork_main/research/math-fleet/workers/w05/runs/20261202T031846Z-mo259173-full/FullClassification.lean#L699-L759)

## Theorem

Write \(\Delta_i f(u)=f(u+e_i)-f(u)\), \(\Delta^k=\prod_i\Delta_i^{k_i}\), and \(|k|=\sum_i k_i\). Call \(k\) admissible when \(0\le k_i\le b\) for every \(i\).

1. At each fixed anchor \(u\), \(\operatorname{Rep}_d(g_u)\) holds if and only if \((\Delta^kf)(u)=0\) for every admissible \(k\) with \(|k|>d\).
2. The exact formal degree is
   \[
   D(f)=\max\bigl(\{0\}\cup
   \{|k|:k\text{ admissible and }(\Delta^kf)(u)\ne0
                        \text{ for some }u\in R^n\}\bigr).
   \]
3. To verify \(D(f)\le d\), it suffices, and is necessary, to test only the admissible indices \(k\) with \(|k|=d+1\), requiring \(\Delta^kf\) to vanish at **all** anchors for each such \(k\).

## Proof

For any \(g:2^I\to R\), define
\[
c_S(g)=\sum_{J\subseteq S}(-1)^{|S|-|J|}g(J).
\]
Then \(g(T)=\sum_{S\subseteq T}c_S(g)\). Indeed, the coefficient of \(g(J)\) in the latter sum is \((1-1)^{|T\setminus J|}\) for \(J\subseteq T\), so it is one when \(J=T\) and zero otherwise. This gives the unique expansion in the Boolean monomials \(1_{S\subseteq T}\) over \(R\).

Suppose a predicate depends on \(U\subseteq I\). If \(i\in S\setminus U\), pair each \(J\subseteq S\) omitting \(i\) with \(J\cup\{i\}\). The evaluations of the predicate's indicator agree in each pair, and the signs are opposite. Hence its coefficient at \(S\) is zero unless \(S\subseteq U\). Summing over a representing family shows \(c_S(g)=0\) for \(|S|>d\). Conversely, suppose those coefficients vanish. For every \(|S|\le d\), use the predicate \(T\mapsto [S\subseteq T]\) with designated support \(S\), repeated exactly the integer representative of \(c_S(g)\) in \(\{0,\ldots,m-1\}\) times. The resulting count reduces to \(\sum_{S\subseteq T}c_S(g)=g(T)\). The empty support gives an always-true predicate for constant coefficients. Zero multiplicities require no predicates. This proves the equivalence for the precise unweighted, finite-family definition of \(\operatorname{Rep}_d\).

Apply the coefficient formula to \(g_u\). If \(S\) contains \(k_i\) bits in each block \(i\), there are \(\prod_i\binom{k_i}{j_i}\) subsets \(J\subseteq S\) with block counts \(j_i\). Thus
\[
c_S(g_u)=\sum_{0\le j\le k}(-1)^{|k|-|j|}
      \left(\prod_i\binom{k_i}{j_i}\right)f(u+j)
    =(\Delta^kf)(u).
\]
The last identity expands the commuting operators \((E_i-1)^{k_i}\), where \(E_i\) is translation by \(e_i\). Every admissible \(k\) occurs as the block counts of a set \(S\), whose size is \(|k|\). This proves part 1. Taking all anchors and the least natural bound gives part 2, since the index and anchor sets are finite.

For part 3, take admissible \(k\) with \(|k|>d\) and choose \(\ell\le k\) of total weight \(d+1\), by selecting \(d+1\) of the \(|k|\) bit positions. If \(\Delta^\ell f\) vanishes everywhere, then so does \(\Delta^{k-\ell}(\Delta^\ell f)=\Delta^k f\). Necessity follows from part 2. The test is vacuous when \(d\ge nb\), exactly as required.

## Edge cases and a check on the anchor quantifier

The empty index is the identity operator, and the maximum includes \(0\) even for the zero function. Every constant function has degree zero. Conversely, for \(m\ge2\), the degree-zero test makes each first difference identically zero, so the coordinate generators make the function constant. For \(n=0\) the domain has one point and the bit set is empty. For \(m=1\) the coefficient ring is zero and the empty family represents the only function. Both cases give degree zero.

One anchor can underestimate the degree. For \(m=4,n=1\), take \(f(0),f(1),f(2),f(3)=0,0,1,3\). Modulo four,
\[
\Delta^2f(0)=1,\qquad
\Delta^3f(0)=3-3\cdot1=0,\qquad
\Delta^3f(1)=0-3\cdot3+3\cdot1-0=2.
\]
The pullback at zero has degree two, while the formal all-anchor degree is three. This also explains why the single-layer test in part 3 uses vanishing as a function.

This ordinary proof identifies the degree already used in w05's classification and adds a finite verification test. The bound on each \(k_i\) is part of the result. The existing Lean file checked the classification itself. This note adds no Lean declaration or checker receipt.
