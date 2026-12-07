# The white center times as a disjoint union of intervals from horizontal black runs

Write $x(a,j)$ for the single-black-seed Rule 30 row at age $a$. A pair $(a,h)$ with $h\ge1$ qualifies exactly when the horizontal row at age $a$ is black on all sites $-h,\ldots,h-2$, and at least one of the two sites $h-1,h$ is black. For each age $a$, set $K(a)$ to the largest qualifying height, taking zero when there is none. The finite light cone ensures $K(a)\le a$. All heights $1,\ldots,K(a)$ qualify. At a smaller height $h'<h$, the needed fringe site $h'-1$ already belongs to the longer black run.

**The nonempty intervals $[a+1,a+K(a)]$ are disjoint and their union is precisely the set of white center times.** This yields an exact equivalent of the registered frequency target using horizontal row data alone,

$$
 \lim_{N\to\infty}\frac1N\sum_{a<N}K(a)=\frac12 .
$$

The convergence remains open.

## The one-step inverse

If all outputs on $[l,u]$ are white, the input row obeys $x(i-1)=x(i)\lor x(i+1)$ throughout that interval. Put $b=x(u)\lor x(u+1)$. Starting at the right, the input cells $u-1,u-2,\ldots,l-1$ all equal $b$. When $b=0$, both fringe bits are zero too, so the expanded interval $[l-1,u+1]$ is white. When $b=1$, the entire shifted core $[l-1,u-1]$ is black and at least one fringe bit is black. Each alternative suffices for the indicated white output. The sponsor's [preimage results](https://github.com/WolframInstitute/Rule30PrizeKit/tree/main/equivalents) also use the Rule 30 inverse recurrence.

Start from a white center at time $t$. Repeat the white alternative backwards, expanding the interval by one at both ends. The cone cannot be white back to time zero, since it contains the initial black origin. At the first black alternative the source age is $a=t-h$ and the condition is exactly the qualifying pair above. Conversely each qualifying pair gives the white row $[-h+1,h-1]$ at age $a+1$. Forward evolution on its all-white triangle gives the white center at $t=a+h$. If two source ages led to the same $t$, the earlier one's white triangle would contain a required black cell of the later source. This proves both existence and uniqueness. The proof also applies to other initial rows with a black origin whenever these horizontal runs are finite.

## Prefixes and the limit

If $W(N)$ counts the white origin bits at ages $0,\ldots,N-1$, the exact identity is

$$
 W(N)=\sum_{0\le a<N}\min\{K(a),N-a-1\}.
$$

Only one source interval can cross the upper cut. If $W(N)/N\to w<1$, every source interval has length $K(a)=o(a)$. Indeed
$W(a+K(a)+1)-W(a+1)=K(a)$, and if $K(a)\ge\epsilon a$ along an unbounded subsequence the two asymptotics would force $K(a)=wK(a)+o(a+K(a))$, a contradiction. If instead the untruncated averages of $K$ have a finite limit, subtract their consecutive partial sums to get $K(a)=o(a)$. In either case the sole crossing interval contributes $o(N)$, so the truncated and raw averages have the same limit. Apply this in both directions at $w=1/2$.

For an explicit evaluation of $K(a)$ when site $-1$ is black, let $L$ and $R$ be the consecutive black lengths extending left and right from $-1$, including $-1$ in both. The first white on the right is at position $R-1$. Then
$K(a)=\min(L,R-1+x(a,R))$.
When $-1$ is white, $K(a)=0$. For comparison a fair independent spatial row has qualifying probability $(3/2)4^{-h}$ at height $h$ and expected $K=1/2$, by summing the geometric series. No independence assertion is made for any row of the singleton orbit.

## Direct replay

The accompanying program evolves all physical cells through the first 524,288 rows. It recomputes $K(a)$ both from the two run lengths and by inspecting every required cell. Every white center sample has exactly one predicted source, and every black sample has none. There are 261,775 white samples, and the raw source-weight sum is 261,776 because one interval crosses the final cut. The highest radius is 9, first seen at age 296,405. The finite checks and independently reviewed all-scale mathematical argument are separate from the Lean checker. Run **node check_caps.mjs**.

## A local conservation law

Let $d(a)$ be the distance from the origin to the nearest black site in row $a$. Because both extremal cone sites are black, $0\le d(a)\le a$. Put $W_r(a)=1$ when the centered interval $[-r,r]$ is all white and zero otherwise. The disjoint inverse alternatives above give the pointwise identity
$$
 W_r(a+1)=W_{r+1}(a)+\mathbf 1_{\operatorname{Cap}(a,r+1)}.
$$
Summing in $r$ gives **$d(a+1)+\mathbf1_{x(a,0)=0}=d(a)+K(a)$** because $W_r(a)=1$ exactly for $r<d(a)$. Consequently the raw prefix sum differs from the white count by exactly the spatial distance on its last row,
$$
 \sum_{a<N}K(a)=W(N)+d(N).
$$
All 524,288 one-step identities and the exact endpoint $d(524288)=1$ pass the independent physical-row replay.

The one-step law shows $d(a+1)=K(a)$ when the center is black. On a white-center age $K(a)\le1$, since any qualifying height at least two would require the center to be black. Thus $d(a+1)\le\max\{d(a),K(a)\}$. If the raw average tends to one half, subtraction of consecutive prefix asymptotics gives $K(a)=o(a)$ and hence $d(a)=o(a)$. In the other direction, the all-white cone at age $a$ gives $d(a)$ consecutive white origin samples from $a$ onward. If the white density tends to one half, this forces $d(a)=o(a)$. These are direct proofs of the stated equivalence.

The finite-radius variant identifies a precise possible residual for temporal limits of the singleton configuration. At each fixed $L$,
$$
 \sum_{a<N}W_0(a)+\sum_{r<L}W_r(N)
  =\sum_{a<N}\left[W_L(a)+\min\{K(a),L\}\right]
$$
because $W_r(0)=0$. For a time-stationary measure on configurations, take expectations of the pointwise identity and telescope in $r$. Continuity from above of the centered white cylinders gives
$$
 \Pr[x(0)=0]=\Pr[x\ \text{is the all-white row}]
             +\sum_{h\ge1}\Pr[\operatorname{Cap}(h)].
$$
This separates finite horizontal word statistics from escape to the spatial vacuum in any subsequential time-stationary limit. Neither term is determined analytically for the singleton trajectory. Stephen Wolfram's [NKS note on Rule 30](https://www.wolframscience.com/nks/notes-2-1--rule-30/) reports numerical white-block frequencies and the corresponding white triangles.

## Prior work

The four possible predecessors of a white interval and the decomposition of the finite-seed triangle into disjoint white triangles were already derived in **lhallee/rule30-open**. That work charges triangular areas to earlier black runs and gives the conditional global black population bound $2N^2/(M_N+3)$ in terms of the longest horizontal black run. The sponsor kit also formalizes the one-step white-versus-black inverse, existence of a solid ancestor for a centered singleton gap, and quantitative rewind estimates. The fixed-column height $K$, the unique source formula with its two fringe sites, the nearest-black coboundary, and the raw Cesàro equivalence above use those facts. We credit the white-triangle mechanism to the existing sources. The independent direct implementation and finite replay are included for the registered setting.

* [Black density from row runs, frozen source](https://github.com/lhallee/rule30-open/blob/a3b4a64f8423bbc8380149a021f39e528b4ea189/negative-results/structure/black-density-from-row-runs.md)
* [Rule30VacuumGapAncestry.lean, frozen sponsor source](https://github.com/WolframInstitute/Rule30PrizeKit/blob/46066f978db53af2857705061b9e08fad91203bb/lean/Ruliology/CellularAutomata/Rule30VacuumGapAncestry.lean)
* [Rule30CheckerboardDensity.lean, frozen sponsor source](https://github.com/WolframInstitute/Rule30PrizeKit/blob/46066f978db53af2857705061b9e08fad91203bb/lean/Ruliology/CellularAutomata/Rule30CheckerboardDensity.lean)

The last source already proves that zero upper density of the observed black bits along growing intervals is equivalent to negligible exceptional dates outside a two-sided vacuum-or-checkerboard window. It includes a quantitative bound on these exceptions. We do not present that endpoint classification as a new result.
