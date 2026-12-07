# Exact scope of the ordinary alteration certificate

For positive k and any t, an initial order n ≥ k·2^t satisfies

\[
2\binom nk \le (n-k2^t)\,2^{\binom k2}
\]

if and only if \(2t+3\le k\). The forward witness in the feasible range is \(n=(k+1)2^t\), from the earlier factorial-based Lean estimate. The converse quantifies over all initial orders.

Set \(q=2^t\) and \(m=kq\). When \(1\le k\le2t+2\), the eightfold/doubling calculation in the companion note yields \(2\binom m{k-1}\ge(2q)^{k-1}\) for \(t\ge3\). Since \(\binom k2\le(t+1)(k-1)\), this pays the full increment \(2^{\binom k2}\). The twelve cases \(t<3,\ 1\le k\le2t+2\) satisfy the required increment directly. The starting deficit is strict because \(\binom mk>0\), so Pascal induction excludes *every* \(n\ge m\).

This is an exact classification of the stated sufficient condition of Erdős's 1961 proof in the family of target orders \(k2^t\). The method does not determine the actual diagonal Ramsey number or the limiting value in Erdős problem 77. The positive all-index numerical bound had an earlier independent strict native check. The four new sources contain the converse and the equivalence; their own acceptance requires strict Lean execution.

| t | k | Twice the marginal count | One-vertex budget |
|---:|---:|---:|---:|
| 0 | 1 | 2 | 1 |
| 0 | 2 | 4 | 2 |
| 1 | 1 | 2 | 1 |
| 1 | 2 | 8 | 2 |
| 1 | 3 | 30 | 8 |
| 1 | 4 | 112 | 64 |
| 2 | 1 | 2 | 1 |
| 2 | 2 | 16 | 2 |
| 2 | 3 | 132 | 8 |
| 2 | 4 | 1120 | 64 |
| 2 | 5 | 9690 | 1024 |
| 2 | 6 | 85008 | 32768 |
