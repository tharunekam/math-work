# No five marks in any integral reciprocal presentation with \(K\le10^{10}\)

In the [stock reciprocal coordinates](../huff-progressions/stock/R2Accepted.md), every chart with five or six positive integral marked inputs requires \(K>10^{10}\), with \(V\) unrestricted. The least possible \(K\) for two, three and four positive marks is respectively 44436, 32233275 and 1579430475. The unique primitive chart and marked subset at each minimum are listed below.

| Marks | Minimum \(K\) | Primitive chart | Marked inputs |
|---|---:|---|---|
| Two | 44436 | \((1,2,23)\) | \(1,10\) |
| Three | 32233275 | \((1,2,53)\) | \(1,8,25\) |
| Four | 1579430475 | \((1,2,53)\) | \(1,8,12,25\) |

The [earlier reciprocal census](../huff-progressions/ReciprocalHuff.md) covered every \(K\le5000000\) and 1189 selected divisor-rich \(K\) up to \(10^{10}\). The present bound covers every integer in the entire latter range by enumerating only base rows that the [319 full chart classifications](ThreeSmallOrdinates.md) leave eligible.

## Restricting the base row

Write \(k,l,n,w,s\) for the positive integers in the zero-input row and \(D=k-n\). Every marked ordinate divides \(D\), and the [primitive normalization](../huff-progressions/stock/ReciprocalRightInverse.md) gives its exact minimal \(K\) for any prescribed subset. If three marked ordinates are at most \(10^6\), the 319 charts give six possible five-input models, and their exact least five-input \(K\) all exceed \(10^{10}\). Otherwise a five-input witness has three distinct marked divisors of \(D\) greater than \(10^6\). At least one of their three complementary divisors is at least three, so \(D>3000000\).

Set \(s=l-n,\ z=nl\). Then \(K=kl\) and \(ksw=nl(k+w)\) imply
\[
(sk-z)(sw-z)=z^2.
\]
Both factors are positive since \(1/k+1/w=s/z\). In particular
\[
D\le n^2(l^2+1)/(l-n)\le(l-1)^2(l^2+1).
\]
At a fixed gap threshold \(D_0\), it suffices to take \(2\le l\le\lfloor K_{\max}/(D_0+2)\rfloor,\ 1\le n<l\). For each pair, the first factor must give \(k\) between \(D_0+n+1\) and \(\lfloor K_{\max}/l\rfloor\). Its positive complementary divisor determines \(w\). The verifier enumerates the resulting divisors with both congruences checked exactly. The three positive base coordinates \(l(k+w),lw,ws\) yield the unique primitive model by dividing their lcm by each of them. Any integral scaling of the coefficients preserves its ordinates after rescaling the inputs to that primitive model.

For every base row, loop over \(y=D/j>10^6\) with \(j\) a positive divisor of \(D\). On its specific primitive chart the original cubic increases strictly, so binary search determines whether a positive integral input has that exact ordinate. Across the whole range there are 988899 base rows. Exactly 421 support one such large ordinate, and none support two. This excludes the three large ordinates required in the remaining case.

## Independent computation and sharp smaller minima

A second verifier first reduces \((l-n)/(nl)=r/t\) to lowest terms before factoring \((rk-t)(rw-t)=t^2\). For each base row it enumerates every positive \(x\) with \(F(x)\le D^2\), tests an integer square root and then requires its divisibility into \(D\). It independently reproduces every block's base-row count and large-mark count. It performs 72618396 direct cubic tests above the ordinate threshold and recovers all 421 controls. For example the primitive chart \((1,3,1735)\) has \(x=577,y=1001096\) dividing the base difference \(3003288\).

To determine the minimum \(K\) for two marks, the original ordinate enumeration through \(4000\) supplies every two-small-mark subset and its exact primitive reciprocal parameters. The complementary search through \(K=44436,D>4000\) has one eligible base row, at \(K=41400\); it has zero marked divisors of \(D\) greater than 4000. For three and four marks the small-ordinate lists and their subsets come from the complete 319-chart data. The complementary searches through the proposed minimum \(K\) and \(D>1000000\) give respectively zero and 279142 base rows. No base row in the latter supports a marked ordinate greater than one million. In each case the displayed primitive chart supplies the exact attaining integer presentation.

Run `node verify-reciprocal-K-range.mjs` and `node independent-reciprocal-K-range.mjs`. The accompanying JSON supplies complete per-block counts and positive controls. No Mordell–Weil independence or rank assumption enters the reciprocal search.

## All positive inputs on the 421 selected models

The 421 positive large-ordinate controls come from 421 different primitive charts, disjoint from the 319 in the small-ordinate classification. An unrestricted fixed-fiber replay on every one of these 421 models proves their complete positive inputs, including ordinates outside the reciprocal presentation. Across 1,278 square classes, 376 charts have one positive input, 40 have two and five have three, giving 471 marked inputs in total. For example `(1,3,1825)` has exactly `x=5,607,1680`, with ordinates `936,1107776,5097161`.

Each stored base row is checked for the original reciprocal relations and range, each seed ordinate divides its base difference, and every chart is independently recovered by fixed-fiber norm arithmetic. The 421 distinct matching rows exhaust the independently proved total number of large-ordinate row hits. Run `node verify-large-ordinate-controls.mjs`.
