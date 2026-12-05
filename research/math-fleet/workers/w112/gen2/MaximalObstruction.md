# An odd obstruction from a maximal extension

Let $X$ be a finite integral-acyclic complex of dimension $n\ge 2$ on $m$ vertices. Write $k=m-n$, let $E_X$ be its absent $n$-element ridges, and let $D_X$ consist of the $(n+1)$-element faces containing at least three ridges of $E_X$. For a family $W$ of ridges, $O(W)$ consists of the top cofaces that contain an odd number of members of $W$.

If $X$ has no same-vertex acyclic extension of dimension $n$ containing every ridge, some nonempty $W\subseteq E_X$ satisfies $\varnothing\ne O(W)\subseteq D_X$. This statement allows missing faces in every lower dimension.

Choose an inclusion-maximal acyclic $n$-dimensional extension $Y\supseteq X$ on these vertices. A top coface with exactly one missing ridge permits an elementary expansion of $Y$, so no such coface exists. If all $(n-1)$-element faces lie in $Y$, take $W=E_Y$. The parity theorem of the accepted reduction R2 gives $O(W)\ne\varnothing$ for any still missing ridge. Each member of $O(W)$ has at least three missing ridges, since one is impossible. Thus $O(W)\subseteq D_Y\subseteq D_X$.

Otherwise fix a missing $(n-1)$-element face $e$ and an exterior vertex $u$. The ridge $r=e\cup\{u\}$ is missing. If every face $r-\{x\}$ for $x\in e$ were present, the free pair $(e,r)$ would enlarge $Y$. Fix $x\in e$ for which that face is missing. Every top face $r\cup\{v\}$, $v\notin r$, has three distinct absent ridges obtained by deleting $u,v,x$. Its whole star is therefore bad. Take $W=\{r\}$. The star is nonempty since $X$ has exact dimension $n$.

## Applying a small-support classification

Suppose $|D_X|\le2k-2$ and there is a witness as above. The binary second-weight classification leaves two possible supports.

* If $O(W)$ is the full star of a ridge $r$, each of its $k$ cofaces is bad and hence new. In particular $r$ is unused even if present. Mark $r$, then mark one actually absent ridge in each remaining bad coface. At most $1+|D_X|-k\le k-1$ marks suffice. The strict small-cover theorem gives an extension. The same method reaches $|D_X|\le2k-1$ in this branch using the equality-inclusive cover theorem.
* Otherwise $O(W)$ is the symmetric difference of the stars of two adjacent ridges. Its size is $2k-2$, so $D_X=O(W)$. Only the joint top simplex can be old in these stars. When it is old, the two marked coordinates of any two full cycles agreeing on absent ridges differ by a common integer multiple of its signed boundary column. One new apex simplex through the first ridge provides the remaining integral coordinate. Removing the old and new columns leaves a cycle vanishing on both ridges. Coning it to a vertex outside the joint gives actual avoiding faces. The checked sparse signed-column basis then selects physical avoiding columns. When the joint is absent, both marked ridges are unused and the common-apex theorem applies directly. The accepted canonical reduction covers small codimensions.

The source of the final geometric implication pins the finite classifier interface. It allows every possible lower skeleton. Its pinned checker and the independent formalization of the finite classifier are pending at this checkpoint. [Classifier interface](SecondWeightInterface.lean) · [Geometric implication](SecondWeightApplication.lean)

The maximal-extension and two-star proofs are staged as separate kernel-check targets. [Obstruction](MaximalObstruction.lean) · [Relative coordinates](SharedCoface.lean) · [Two-star extension](TwoStar.lean)
