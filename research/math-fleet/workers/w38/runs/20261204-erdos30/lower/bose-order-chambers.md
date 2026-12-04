# Integer deformations of complete Bose–Chowla rulers

At order \(b=7\), the Bose parent \(D=\{1,6,18,20,21,27,31\}\subset\mathbb Z/48\) has shortest full affine crop of **span 28**. Dilate by \(11\), translate its mark \(11\) to zero, and choose the ordinary representatives
\[
(0,7,17,28,42,43,46).
\]
Keeping their 21 pairwise distances in exactly the same strict order gives the integer ruler
\[
(0,4,9,15,22,23,25).
\]
Its positive differences are \(1,2,\ldots,11,13,14,15,16,18,19,21,22,23,25\). Thus its span \(25\) saves three against *every* full affine crop of \(D\). The containing integer interval, after adding \(1\), has length \(26\). This is a complete seven-mark finite construction. Shorter intervals and higher orders require separate arguments.

The normalized real ruler problem and exact chamber certificates were previously studied by Esther Notik. Her preprint establishes the unrestricted real and integer optima through ten marks. A separate preprint also reports local chamber shortening for Bose examples at orders \(7,9\). Here the finite comparison is with the best **across all** unit dilations and cuts of the specified parent. At order \(9\) a local shortening need not improve the best affine crop. [Notik (2026)](https://arxiv.org/abs/2611.22656) · [*Prefix-Complete Rigidity*, Theorem 1.3, unrefereed manuscript](https://airr.science/papers/ARR-2026-0AM2DRPZJN92WSR1/versions/v1/)

## Exact chamber census

For a fixed original edge order, let \(v_j\in\{0,1\}^{b-1}\) be the indicator of the consecutive gaps forming the \(j\)-th shortest edge and put \(v_0=0\). A normalized real ruler in this chamber has gap vector \(g\) satisfying \((v_j-v_{j-1})g\ge1\) for every \(j\). All \(g_i\ge1\) follow since each gap is itself an edge. For any nonnegative weights \(y_j\) with coordinatewise residual \(z=\mathbf1-\sum_jy_j(v_j-v_{j-1})\ge0\), the span is bounded below by \(\sum_j y_j+\sum_i z_i\). This is a direct linear combination of valid inequalities.

In the displayed seven-mark chamber, one exact certificate uses weights \(10,5,5,2,2,1\) at positions \(1,2,4,5,10,11\) in the ordered transition rows. Their weighted sum is \((1,1,1,1,1,1)\), proving span at least \(25\) even with real gaps. The supplied verifier checks both this witness and a complete family of rational dual certificates for the following finite parents.

| \(b\) | Unit and start-mark pairs | Cases after reflection and duplicate removal | Best full affine crop span | Best normalized real or integer span in these chambers |
|---:|---:|---:|---:|---:|
| 5 | 40 | 10 | 11 | 11 |
| 7 | 112 | 28 | 28 | 25 |
| 8 | 288 | 24 | 37 | 37 |
| 9 | 288 | 36 | 47 | 47 |
| 11 | 352 | 88 | 74 | 74 |
| 13 | 624 | 156 | 111 | 111 |
| 16 | 2048 | 128 | 183 | 183 |

For modulus \(M=b^2-1\), a full affine crop consists of a unit dilation, an arbitrary cyclic translation, and ordinary representatives. Up to an ordinary translation, each such ruler is obtained by anchoring one of its \(b\) marks at zero. Its span is \(M\) minus the outer cyclic gap. Reflection reverses the gap vector and preserves the optimization problem. The exact checker regenerates all 3,752 unit/anchor pairs, checks coverage of the 470 distinct gap vectors up to reversal, checks the field construction and relative differences for each parent, and validates the sparse integer numerators of every dual. Crop witnesses attain the lower values in each row except \(b=7\), where the displayed ruler does. The proof of the table uses no numerical solver result.

Exploratory linear programs at \(b=17,19,23,25,27,29,31,32\) did not produce any improvement over each parent's best affine crop. The first two searched all reversal-reduced linearizations. The last six searched the first 500 by original span. These exploratory negatives have no exact dual packet here.

## A uniform bound for the largest-gap cut

Let \(g_1,\ldots,g_b\) be the cyclic gaps of any Bose parent or affine copy. Its nonzero modular differences cover every residue except the multiples of \(b+1\), once each. Cut the largest gap \(G\). Each ordinary edge of length \(d<G\) occurs whenever \(b+1\nmid d\): an arc winding over the cut would have to traverse \(G\). All internal adjacent gaps \(g<G\) are distinct, so their edges have sorted rank at least \(g-\lfloor g/(b+1)\rfloor\). In a normalized real realization each edge is at least its rank. Therefore a largest-gap cut of span \(S=M-G\) can save at most
\[
\sum_{g\ne G}\lfloor g/(b+1)\rfloor\le\lfloor S/(b+1)\rfloor\le b-2
\]
inside its chamber. The seven-mark improvement above uses a different outer gap, of size \(2\).

## Arbitrary cuts on average

Choose a unit edge \(c\) uniformly from the \(M\) unit edges of the cycle, let \(G_c\) be the gap containing it, and write \(L_c\) for the minimum normalized real span in the corresponding edge order. For \(1\le t<M\), let \(w_c(t)\) count the represented directed arcs of lengths \(d\le t\) which cross \(c\). The number of ordinary differences of length at most \(t\) is exactly \(t-\lfloor t/(b+1)\rfloor-w_c(t)\). Apply this to each internal adjacent gap and then enlarge the error sums to all \(b\) gaps:
\[
M-L_c\le G_c+(b-1)+\sum_i w_c(g_i).
\]
A directed arc of length \(d\) crosses exactly \(d\) unit edges. Thus \(\mathbb E w_c(t)\le t(t+1)/(2M)\), and \(\mathbb E G_c=\sum_i g_i^2/M\). Consequently
\[
\mathbb E(M-L_c)\le \frac{3}{2M}\sum_i g_i^2+b-\tfrac12.
\]

If \(Y_k\) is the number of marks in a uniformly translated \(k\)-site window, the number of empty windows is \(\sum_i(g_i-k)_+\). Summing over \(1\le k<M\) gives
\[
\sum_{k=1}^{M-1}\Pr(Y_k=0)
=\frac{\sum_i g_i^2/M-1}{2}.
\]
The relative-difference identity gives \(\operatorname{Var}(Y_k)\le\mu=bk/M\), as computed in the companion Bose window note. Since the squared deviation on an empty window is \(\mu^2\), \(\Pr(Y_k=0)\le M/(bk)\). Writing \(H_{M-1}=\sum_{k=1}^{M-1}1/k\) gives the explicit uniform bound
\[
\mathbb E(M-L_c)\le b+1+3(M/b)H_{M-1}.
\]
The attained minimum is at most \(M-G_c\), so \(M-L_c\ge0\). Markov's inequality then gives at most \([b+1+3(M/b)H_{M-1}]/D\) of unit cuts admitting a saving of \(D\) or more relative to the full circumference. This average weights a gap by its length, corresponding to uniform cyclic translations. It does not exclude exceptional optimizing cuts.

## Reproduction

The standalone exact checker reads the 43,067-byte dual packet, uses the existing exact field helper, and prints the recorded JSON. Its calculations use integers and rational numbers. The separate search and dual-generation programs use SciPy/HiGHS to propose gap vectors and sparse duals. Neither program is a dependency of the exact verifier. The finite census and the average bound leave the sought uniform all-interval Erdős 30 construction open.
