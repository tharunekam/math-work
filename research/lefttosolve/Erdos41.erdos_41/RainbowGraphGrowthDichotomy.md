# Coarse score growth on rainbow sums

Let \(A=\{a_1<a_2<\cdots\}\subseteq\mathbb N\) be \(B_h\). Fix a partition into \(k\) colours and a positive integral slot vector \(s\) of sum \(h+1\). Assume some unbounded ranks \(n\) have \(a_n\le Dn^h\) and each colour has at least \(\eta n\) vertices among the first \(n\). Call a rank balanced if it satisfies the latter colour condition. For an integer score \(f\) on the vertices, let \(L_n(f)\) count distinct pairs
\[
 \left(\sum_{i,j} x_{ij},\ \sum_{i,j}f(x_{ij})\right),
 \qquad x_{ij}\in A_i\cap[0,a_n],\quad 1\le j\le s_i.
\]

If \(f\) has unbounded distance from every real slope \(\lambda a\), then
\[
                 L_n(f)/n^h\longrightarrow\infty
                 \qquad(n\to\infty\text{ through balanced ranks}).
\]
If \(f(a)=\lambda a+O(1)\), then \(L_n(f)=O(a_n+1)\). On each cofinal set of physically critical, balanced ranks this gives an exact dichotomy. There are \(O(n^h)\) physical labels at such ranks, so in the first alternative the mean number of integer scores per attained physical label tends to infinity. For an arbitrary real score use \(f_\varepsilon(a)=\lfloor f(a)/\varepsilon\rfloor\) at any fixed \(\varepsilon>0\); the dichotomy is unchanged, and the sum of the rounded scores approximates the scaled unrounded sum to within \(h+1\).

## Why bounded growth along one subsequence suffices

Suppose instead \(L_n(f)\le K n^h\) along an unbounded sequence of balanced ranks. Work in the ordinary graph group \(\mathbb Z^2\) with vertices \(v(a)=(a,f(a))\). Each pure or mixed \(h\)-fold sumset has the exact physical number of multiset labels because its projection to the first coordinate is injective. In particular each pure \(h\)-fold colour sumset \(U_{i,n}\) has size comparable to \(n^h\). The lifting and triangle-inequality proof of *RainbowHigherSumRigidity.md* applies verbatim to these graph sets: the physical diameter in that finite argument served only to upper-bound the number of mixed graph labels. The current hypothesis upper-bounds precisely that number. After translating each colour sumset by its fixed pure anchor, their union \(U_n\) is contained in one proper coset progression of rank \(O_{K,\eta,h}(1)\) and size \(O_{K,\eta,h}(n^h)\). Consequently every fixed iterate \(tU_n-uU_n\) has this same order of cardinality, with constants allowed to depend on \(t,u\).

Normalize by a fixed anchor in each colour at all ranks, let \(U\) be the increasing union, and fix a colour \(i\). In any one horizontal fibre of \(tU-uU\), a set of \(m\) different graph points lies inside a sufficiently late good graph prefix. Its translates by \(U_{i,n}\) are pairwise disjoint, since the latter projects injectively onto its physical coordinates. They lie in a bounded extra iterate of \(U_n\). Hence \(m=O_{t,u,K,\eta,h}(1)\), uniformly over the physical coordinate. The identical argument works even when the good graph ranks and the good physical ranks have no intersection.

Along the independently given good physical ranks, the physical coordinates \(S\) of the infinite normalized pure sumset of colour \(i\) occupy a positive proportion of intervals of length \(O(n^h)\). Therefore there is a finite \(E\subset\mathbb Z\) with \(S-S+E=\mathbb Z\). Explicitly, distinct disjoint translates of \(S\) are bounded in number by counting them on those same intervals; a maximal such family gives the cover. Translating \(S\) does not affect this step.

For each integer \(m\) fix \(e_m\in E\) and a difference of two points of the graph pure sumset whose first coordinate is \(m-e_m\). Add \((e_m,0)\), obtaining \((m,g(m))\). The vectors representing the additive defect of \(g\) lie above physical zero in \(3U-3U+(3E'-3E')\), with \(E'=\{(e,0):e\in E\}\cup\{0\}\). This is a finite set in that fibre by the uniform fibre estimate. Thus \(g\) has bounded additive defect. Likewise each vertex, after subtracting its fixed colour anchor, lies in its normalized pure sumset by padding with \(h-1\) copies of the anchor. Comparing it to the representative for its physical coordinate puts the score discrepancy in another finite horizontal fibre. It follows that \(f(a)=g(a)+O(1)\), allowing the finitely many constant anchor shifts and using bounded additivity once. The elementary homogenization \(\lambda=\lim_{j\to\infty}2^{-j}g(2^j)\) yields \(g(m)=\lambda m+O(1)\). Indeed the same limit on each integer \(m\) is an additive function of \(m\), and its distance from \(g(m)\) is uniformly bounded by the original defect bound. This proves the divergence statement. Conversely at any fixed physical label all integer scores lie in an interval of bounded length if \(f(a)-\lambda a\) is bounded; there are at most \((h+1)a_n+1\) possible labels.

This counts attained lattice labels directly and does not imply a rate of divergence. The assumptions allow critical growth on a subsequence and hence do not decide the unrestricted Erdős 41 lower-density question.
