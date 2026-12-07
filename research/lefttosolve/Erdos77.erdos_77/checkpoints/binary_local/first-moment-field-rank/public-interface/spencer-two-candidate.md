# Inverting the binomial test at two consecutive integers

For \(r\ge1\), an integer \(B\ge0\), and \(u=\lfloor(2^r r!B)^{1/r}\rfloor\), let \(L=\lfloor(u+r-1)/2\rfloor\) and \(H=\lfloor(u+r)/2\rfloor\). Suppose \(r\le L+1\) and \((r-1)^2+1\le2(2L+1-r)\). Then the largest \(n\) satisfying \(\binom nr\le B\) is \(H\) if \(\binom Hr\le B\), otherwise it is \(L\). The two candidates differ by at most one.

To see this, write \(x=2n-r+1\). Pair the outer factors of \(n(n-1)\cdots(n-r+1)\) moving inward. After doubling both entries, each pair has product \(x^2-d^2\) for \(0\le d\le r-1\). It lies between \((x-1)^2\) and \(x^2\) whenever \(2x-1\ge(r-1)^2\). An unpaired term equals \(x\). This proves \((2n-r)^r\le2^r r!\binom nr\le(2n-r+1)^r\). The upper bound ensures feasibility at \(L\). The lower bound excludes every \(n>H\).

Putting \(r=k-2\), the test is Spencer's 1977 local-lemma condition upon taking \(B\) to be the integer cutoff on \(\binom nr\). The reproducer brackets \(e\) with 50 decimal places, uses both endpoints to bound the integer root, then independently checks the complete inequalities at the reported maximum and its successor. In all seven cases the two wide integer coefficient budgets give the same scaled root. The resulting integers are maxima of this sufficient condition. Each provides a lower bound for the actual diagonal Ramsey number via Spencer's theorem.

The original Ramsey and field arguments are credited in the earlier Spencer note. The new Lean files and their exact-order consequences await strict kernel replay. The JSON records the enumerated integer computations.

| k | Largest initial order satisfying Spencer's condition |
|---:|---:|
| 17 | 2224 |
| 244 | 648629261655883824352811143772510995319 |
| 246 | 1308252215842100383737428128571016568319 |
| 248 | 2638492992385286796854144638304953809377 |
| 256 | 43623337851918395800772369881615814972089 |
| 286 | 1602473720321164212309589842801276958623521494 |
| 300 | 215456613564781838221543060545045498803072173322 |
