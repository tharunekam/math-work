# Logarithmic growth for the rank-marked sumset on every cubic-price prefix

Fix \(h\ge2,D>0\). Let \(0\le a_1<\cdots<a_n\) be an ordinary integer \(B_h\) row with \(a_i\le D i^h\) at every rank. Write \(B,C\) for the rank-parity classes and \(B',C'\) for their lifts \(a_i\mapsto(a_i,i)\in\mathbb Z^2\). For each \(k,l\ge0\) with \(k+l=h+1\) and \(k\ge1\),
\[
         |kB'+lC'|\gg_{D,h} n^h(\log n)^{c_{D,h}}
\]
for an explicitly specifiable \(c_{D,h}>0\). Interchanging the colors includes \(k=0\). In particular the ordinary cubic problem forces supercritical mixed *rank*-marked growth on every sufficiently large terminal, without postulating a field curve, auxiliary label, tangent law, or special donor class.

There is a stronger raw statement at a larger fixed order. For every prescribed coloring with at most \(q\) colors there is a fixed \(t=t(D,h,q)\) such that at each sufficiently large \(n\) there are
\[
       \gg_{D,h,q} n^{2t+h}
\]
true equalities between two \((t+h)\)-site sets, with all \(2(t+h)\) sites different. Both sides have the same color multiset, and their sums of the original ranks differ by at least \(hn\). At least \(\gg_{D,h,q}n\) of these equalities can be selected with their **entire supports mutually disjoint**. No rank map is claimed to have discrepancy \(hn\) already at order \(h+1\). The order-\(h+1\) conclusion is the sumset size estimate above.

## A short test for any steep pair

Let \(S\) be a set of distinct physical \(h\)-sums of sites of a single color, inside \([0,W]\), where underlying weights take values in \([0,R]\). Let \(x<y\) be any two sites of one common color (possibly different from the color of \(S\)), with \(d=y-x\). If integers \(J,T\ge1\) satisfy
\[
           (J+1)|S|>W+JTd+1 ,
\]
two of the translates \(S+jTd,\ 0\le j\le J\), overlap. For some \(1\le u\le J\) there are thus equal color-balanced words consisting of an \(h\)-word on each side and \(uT\) copies of \(x\) or \(y\). Their absolute weight discrepancy is at least
\[
           uT |w(y)-w(x)|-hR .
\]
This is valid without a growth assumption. It permits repeats. For ranks \(w(a_i)=i\), having two sites early but separated by a positive fraction of all ranks gives a large discrepancy since their physical difference has the small *power* scale of that fraction. The next construction removes the repeated driver, gives the sharp order of the number of resulting comparisons, and also dispenses with any regularity assumption on the coloring.

## A squarefree construction with many choices

Set
\[
 J=\lceil 2(hD+2)(4q)^h h!\rceil+2,\qquad J_0=qJ .
\]
Take an integer \(t\ge4(8hJ_0+2)\) with \(t^{h-1}\ge D(8hJ_0+2)^h\). All constants below are fixed before \(n\). Among the ranks in \([n/2,n]\) choose a most frequent color. Let \(S\) be the physical \(h\)-sums of distinct sites of that color. Ordinary \(B_h\) makes these sums all distinct. For sufficiently large \(n\), \(|S|\ge n^h/((4q)^h h!)\). All of \(S\) lies in \([0,hDn^h]\).

For \(j=1,\dots,J_0\) take the mutually disjoint early rank intervals
\[
      \big[(8hj+1)n/t,\,(8hj+2)n/t\big].
\]
Their top endpoints are at most \(n/4\). At least \(J\) of the bands have one common most frequent color. Keep \(J\) such bands. In each choose any set \(W_j\) of \(t\) sites of this color. There are \(\gg n^t\) choices in each band. Its physical sum \(w_j\) lies in \([0,n^h]\) by the choice of \(t\). The \(w_j\) are strictly increasing with band locations, since the sets have equal size and all their ranks are strictly ordered. Their *rank* sums lie in \([(8hj+1)n,(8hj+2)n]\); distinct bands therefore have rank-sum separation at least \((8h-1)n\).

All \(J\) translates \(S+w_j\) lie in a common interval with at most \((hD+2)n^h\) integer slots. Writing \(c_v\) for the number of translates containing \(v\), the number of pair intersections is
\[
    \sum_v\binom{c_v}{2}\ \ge\ \sum_v c_v-|\{v:c_v>0\}|
       \ \gg_{D,h,q}\ n^h .
\]
It remains to check disjointness of the late \(h\)-words in these *exact*, rather than approximate, coincidences.

Fix \(d=w_j-w_i\ne0\). The number of pairs of late \(h\)-sets differing in sum by \(d\) and sharing sites is \(O_h(n^{h-1})\). Indeed choose their number \(c\) of shared sites, \(1\le c\le h-1\). After choosing those in \(O(n^c)\) ways, the remaining positive and negative supports are disjoint, each of size \(s=h-c\). If \(2s\ge h\), fixing \(2s-h\) more slots leaves \(h\) signed disjoint slots, determined up to bounded permutations by their signed sum and their sign counts. Two completions would give a true \(h\)-sum equality by crossing the negative slots; equality of multisets, followed by disjointness within each completion, recovers the signed supports. If \(2s<h\), pad the crossed equality to \(h\) with repeated copies of an arbitrary old site to get the same uniqueness. This bounds the overlapping pairs by \(O_h(n^{c+\max(0,2s-h)})\), with exponent at most \(h-1\). There are only \(\binom J2\) shifts being used, so for sufficiently large \(n\) the surviving fully disjoint coincidences still number \(\gg n^h\). All early sites are outside the late block. The late rank sums can differ by at most \(hn\), leaving overall absolute rank discrepancy at least \(hn\).

Choose the \(W_j\) uniformly and independently in their retained bands. Every realization gives the preceding \(\gg n^h\) coincidences. Any one fixed comparison with the specified two early sets and two late sets occurs with probability \(O(n^{-2t})\); its two early bands are determined from their positions. Therefore at least \(\gg n^{2t+h}\) distinct comparisons exist. For the disjoint-support assertion, each fixed site belongs to at most \(O_{h,t}(n^{2t+h-1})\) comparisons: fix its slot and another \(2t+h-1\) slots, leaving \(h\) signed pairwise-disjoint unknowns uniquely completable as above. Greedily removing the comparisons touching a chosen support yields the linear-sized packing. The same signed completion without prescribing a site gives \(O(n^{2t+h})\) total, so the counting exponent is sharp.

## Returning to the requested short marked sumsets

For rank parity, use the preceding construction with **all** slots in a prescribed class \(B\): every interval contains half its ranks from \(B\), so the proof works directly with the bounds displayed for \(q=2\). Write \(s=t+h\). A prefix of rank \(m\) consequently has a positive integer rank discrepancy in \([hm,sm]\), realized as a vector \((0,\delta_m)\in sB'_m-sB'_m\). Choosing geometrically increasing prefix lengths with ratio \(>s/h+1\) gives \(\gg_{D,h}\log n\) distinct vectors in the same physical zero fibre of \(sB'_n-sB'_n\).

Let \(S_0=(k-1)B'+lC'\), a physically unique \(h\)-word set of size \(\asymp_h n^h\), and \(K=|S_0+B'|/|S_0|\). The minimal-growth form of [Petridis' inequality](https://arxiv.org/abs/1101.3507) gives a nonempty subset \(Y\subset S_0\) with \(|Y+jB'|\le K^j |Y|\) for each fixed integer \(j\ge0\). Ruzsa's triangle inequality then gives
\[
       |pB'-rB'|\le K^{p+r}|S_0|.
\]
Translating the physical zero vectors by \(hB'\) gives disjoint copies: equal physical \(h\)-sums have identical site multisets and rank sums. All copies lie in \((s+h)B'-sB'\), so
\[
       (\log n)|hB'|\ll_{D,h} K^{2s+h}|S_0| .
\]
Since \(|hB'|\asymp_h n^h\), this gives the claimed bound, for example with \(c_{D,h}=1/(2s+h)\) using the stated \(t(D,h,2)\).

The exponential-ray separation of the selected prefix sizes counts distinct values of the *same arithmetic zero fibre*, not merely one comparison per unrelated scale. It proves a rank-sensitive expansion result for every hypothetical bounded-price row, while imposing no contradiction on the original unmarked \(B_h\) row.

## Native check on the 20-site Singer example

The adjacent exact verifier enumerates all squarefree sets of ranks for word orders three through eight, groups by the ordinary integer sum, and rejects any overlap of the two supports. The input row has 1,540 distinct triple sums including repeats. At order four it has 321 disjoint equalities and 21 different absolute rank discrepancies. The largest is 22: the sites \(\{6,14,23,7826\}\), of ranks \(2,3,4,20\), and \(\{540,1556,2027,3746\}\), of ranks \(10,12,13,16\), both sum to 7869 and have rank sums 29 and 51. At order seven the maximum is 33. These small-row tests verify counting conventions and concrete witnesses. The uniform order \(t+h\) theorem uses the finite proof above, not this example.