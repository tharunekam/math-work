# Disagreement of the line types in different planes

The [W102 direction design](https://github.com/tharunekam/math-work/blob/d902b42dd18a2fd493498891af6423b884126a7e/research/lefttosolve/mo-460505/DIRECTIONS.md) at a physical point has 66 directions and 143 blocks of size six. This design forces the same physical line to change its local type in different planes. In an all-cyclic geometry let \(t_L\) count the planes in which \(L\) has high Pasch degree three. Write \(\ell=2926\). Then
\[
 \sum_L\min(t_L,13-t_L)\ge2926,\qquad
 \sum_L(2t_L-13)^2\le378062 .
\]
In particular \(\operatorname{Var}(t_L)\le378062/11704<32.302\), unconditionally. The extreme profile \(t_L\in\{0,13\}\) for every line, considered as a numerical example in the [double-signing bound](mixed-pasch-pairs.md), cannot occur. A zero-double profile satisfies the stronger variance bound \(117/4\) there.

## Counts at one point

For any coloring of physical lines, at a point \(p\) let \(d\) be its number of high lines and \(d_Q\) their number in each plane \(Q\ni p\). Each direction lies in thirteen blocks and each pair lies in one. Consequently
\[
 \sum_{Q\ni p}(d_Q-3)^2=d(d-1)-5\cdot13d+9\cdot143=(d-33)^2+198 .
\]
Color by majority of the line's thirteen local types. In a cyclic plane exactly three lines of each type pass through every point. If \(e_{pQ}\) lines at this flag disagree with their local type then \((d_Q-3)^2\le3e_{pQ}\), using \(|d_Q-3|\le3\). Each disagreement occurs at three points of the line. Summing gives \(9\sum_L\min(t_L,13-t_L)\ge198\cdot133+\sum_p(d-33)^2\).

## A weighted inequality

Put \(a_L=2t_L-13\) and \(y_{LQ}=+1\) or \(-1\) for the type in \(Q\). Choose any physical line weights \(-1\le w_L\le1\). Each local point has three flags of each sign. The sum of the six \(w_L\)'s there is the sum of \(w_L-y_{LQ}\). The three nonnegative terms come from the negative local sign, and the three nonpositive terms from the positive sign. For the two unsigned sums \(P,N\), \((P-N)^2\le P^2+N^2\), and each square is bounded by three times its sum of squares. Applying the weighted pair count of the 66-direction design gives
\[
 36\sum_Lw_L^2+\sum_p\Big(\sum_{L\ni p}w_L\Big)^2
 =\sum_{p,Q}\Big(\sum_{p\in L\subset Q}w_L\Big)^2
 \le9\sum_{L,Q\supset L}(w_L-y_{LQ})^2.
\]
Therefore
\[
 \sum_L(2a_Lw_L-9w_L^2)+\tfrac19\sum_p\Big(\sum_{L\ni p}w_L\Big)^2\le13\ell.
\]
The maximum of \(2aw-9w^2\) on the weight interval is \(\phi(a)=a^2/9\) if \(|a|\le9\), and \(2|a|-9\) otherwise. For the seven possible odd absolute values, \(19a^2\le189\phi(a)-2\), with equality only at 1 and 13. Thus \(19\sum a_L^2\le2455\ell\).

## Why equality is impossible

Equality forces \(\sum a_L^2=378070\), with precisely 2,233 pure lines \((|a|=13)\) and 693 weak lines \((|a|=1)\). Their maximizing weights are \(w=\pm1\) and \(w=\pm1/9\), respectively. At any flag containing a weak line, equality in the two applications of the square bound forces all three lines of that local sign to have the same nonzero difference \(w-y\), and all three of the other sign to have zero difference. Therefore the former three are weak with the same physical sign and the latter are pure. The thirteen lines of either local type have connected intersection graph, as the [local checker](line-type-disagreement.cjs) also verifies. It follows by propagation that the weak lines in any plane are either empty or its entire thirteen-line orbit of one local type, all with the same physical sign.

At a point on a weak line, each direction block meets the weak directions in zero or three. The thirteen blocks through a selected direction partition the other selected directions in pairs. Hence there are exactly 27 weak physical lines at this point. Any two of them lie in a common plane and so have the same physical sign. There are just \(3\cdot693/27=77\) points on weak lines. Any single sign present needs at least \(1+2\cdot27=55\) of them, because the 27 weak lines on a point have 54 distinct other points of that sign. Two signs cannot both be present. All 693 weak lines would have one sign, contradicting \(\sum a_L=0\), since pure lines contribute multiples of thirteen and \(13\nmid693\). Finally \(a_L^2\equiv1\bmod8\) for every line. The next allowable sum below 378070 is 378062.

## Mixed local planes

For arbitrary plane types define the high local mark by \(u_Q\ge7\), where \(u_Q\) counts the B and C disjoint partners of the given local line, as in [the pencil calculation](mutual-line-pencils.md). In the cyclic model this mark is the complement of the high Pasch class; the absolute deviations and majority disagreement counts coincide. In the noncyclic local model there are 18 high lines, with \(3,4\) or \(5\) at each point and a total of 15 above the desired three per point. These are direct counts in [the output](line-type-disagreement.json).

With \(n\) noncyclic planes and \(t_L\) now the high-mark counts, write \(a_L=2t_L-13\). In the unweighted proof \(|d_Q-3|\le e_{pQ}+|\nu_{pQ}-3|\), where \(\nu_{pQ}\) is the local high count. Hence \(\sum_L\min(t_L,13-t_L)\ge\ell-5n\). For the weighted proof change exactly \(\nu_{pQ}-3\) positive flags at each noncyclic point to negative, locally restoring three of each sign. A reversed sign adds \(4w_L\le4\) to its squared error. There are \(15n\) reversals and the pointwise square bound has multiplier three. In the final weighted inequality this increases the right-hand side by at most \(20n\). Consequently
\[
 19\sum_L a_L^2\le2455\ell+3780n.
\]
The mixed inequalities and the stronger pure integrality conclusion are necessary conditions for a full geometry.
