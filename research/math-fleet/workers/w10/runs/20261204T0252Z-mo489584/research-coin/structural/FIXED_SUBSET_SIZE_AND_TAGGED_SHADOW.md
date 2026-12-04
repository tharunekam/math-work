# A finite-subset version with integer powers

The signed-offset contradiction in `NEGATIVE_OFFSET_CUBE_CONTRADICTION.md` can dispense with quantitative sunflower bounds, logarithmic estimates, and a separate Loomis–Whitney proof. The only analytic input retained here is the signed strip surplus, obtained from the limiting distribution of the pure denominations. Work in the eventual height \(H\ge2\) of residue zero and write \(q=H-1\), \(k=H+1\). Pure labels in the following counts may be measured in their original units; multiplying the size cutoff by the fixed period affects only constants.

## Equal sums of subsets of fixed size

Suppose a finite set \(E\subset[1,X]\) contains no \(a\) pairwise-disjoint nonempty subsets of a common sum. For each fixed \(j\ge0\), at most \(j!(a-1)^j\) distinct \(j\)-subsets can have any one prescribed sum. At \(j=0\) there is at most the empty subset. For \(j>0\), choose a maximal disjoint subfamily of the sum fiber. Its union consists of at most \(j(a-1)\) labels and meets every display. Deleting a meeting label \(s\) gives a \((j-1)\)-subset at the original sum minus \(s\). The induction bound for that smaller fiber proves the claim. Summation over the at most \(jX+1\) totals gives
\[
 \binom{|E|}{j}\le (jX+1)j!(a-1)^j,
 \qquad (|E|+1-j)_+^j\le j! (jX+1)j!(a-1)^j.
\]
The second bound uses the descending factorial. In particular for fixed \(j,a\) the bad-partner size is \(O(X^{1/j})\). Cube propagation gives the forbidden equal-block condition for every submaximal allowed signed offset and each \(a=r+2\) with \(r\le q\). All such bounds can use the same fixed-exponent constant. For positive offsets of actual rank at least \(r\) use the positive singleton closure. For negative offsets use the corresponding signed closure. If \(d\) is a common block sum, the first new base has amount equal to the old signed offset plus \(d\). Every subset of at most \(r+1\) labels avoids at least one block, so that new base has a full low cube. Repeated shifts yield the prohibited arithmetic progression in the pure residue.

The first-failure word count therefore gives \(O(M(X)^{h-1} X^{1/j})\) shortened words of each fixed length \(h\le H\). Choose \(j>H\). For \(h=H\), normal words account for at most \(H!HX\) possibilities, whence \(M(X)^H\ll X+M(X)^{H-1}X^{1/j}\) and \(M(X)\ll X^{1/H}\). This gives error \(O(X^{1-1/H+1/j})=o(X)\) in the ordered word count. The moments and signed-strip argument use only the leading term. Neither step needs the stronger polylogarithmic bound.

## Tagging all tops for Kruskal–Katona

Choose one \(k\)-subset of distinct exact-rank-\(q\) partners for each rich negative offset. Pair every member of the subset with its top \(t\), the shifted sum of all its members. The tagged \(k\)-subset determines both the untagged label set and \(t\), and the original offset is \(t\) minus the sum of the labels. Thus the number of members in the combined family \(\mathcal F\) is the number of chosen offsets. The ground set is finite and can be embedded in an interval of natural numbers of any sufficiently large length.

Every set in the lower shadow \(\partial\mathcal F\) records one set of \(k-1\) added labels at one top. Protected deletion supplies a path from the corresponding rank-\(q\) singleton base to that top, along which actual ranks never increase. There are \(I=O(M(X)^q)\) admissible initial amounts, by representing any original low amount with at most \(q\) coins from the pure alphabet and the finitely many exceptions. At each step there are at most \(L=O(X^{1/j})\) successors. Consequently \(|\partial\mathcal F|\le I L^{k-1}\). If \(B\ge k\) and \(B^k\le |\mathcal F|\), the integer Lovász form of Kruskal–Katona yields
\[
  (B+1-(k-1))^{k-1}\le (k-1)!\binom B{k-1}\le (k-1)! I L^{k-1}.
\]
The required pinned Mathlib theorem is `Finset.kruskal_katona_lovasz_form` at `0df444a360eaa60ab8c11dca51a86af692955474`. Bounding actual integer labels and tops before tagging suffices. Different paths witnessing the same shadow member only improve the estimate.

## Final integer scale

Put \(e=H^2+H+1\), \(D=He\), and choose any integer \(j>HD\). For a growing integer \(z\), take \(X=z^{Dj}\) and \(B=z^{H^2j}\). Then \(L\ll z^D\), \(I\ll z^{eqj}\), and the signed strip yields \(|\mathcal F|\gg X/L\). For the last assertion, choose a fixed narrow strip with mean signed count larger than twice the required per-offset threshold after accounting for permutations. Low-multiplicity offsets then absorb at most half the strip mass, while each rich offset accounts for at most \(L\) distinct partners.

The identities \(D=H^2(H+1)+H\) and \((H-1)e+1=H^3\) give
\[
 H^2jk+D < Dj,\qquad eqj+DH<H^3j.
\]
The first implies \(B^k\le|\mathcal F|\) for large \(z\). The preceding Kruskal–Katona bound then gives \(B^H\ll I L^H\), contradicting the second strict inequality. All comparison exponents are integers. This is a paper version of the proof. Standalone and integrated Lean receipts must be read separately to identify exactly which declarations passed the pinned compiler.
