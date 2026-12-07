# Recovering the five-cycle after larger edits to an Andrásfai image

Suppose \(G\) is a finite positively weighted triangle-free graph of minimum weighted degree at least \(1/3\), with total mass one and true sparse-half cost at least \(1/50-\varepsilon\). Suppose a spanning subgraph \(F\) maps to an Andrásfai graph and the mass of \(E(G)\setminus E(F)\) is at most \(\xi\). If
\[
                         \theta=\varepsilon+\xi\le 1/600000 ,
\]
then \(G\) itself has a five-cycle homomorphism. This strengthens the preliminary \(1/25000000\) edit-recognition range and applies at the larger constant even if \(F\) has vertices of very low degree.

Complete the allowed pairs of \(F\) under its specified homomorphism to obtain \(H\). Each half in \(F\) has energy at least \(1/50-\theta\). Consequently the same is true on \(H\). Write \(\alpha,\rho\) for the independence ratio and ordered density of \(H\). The [common interval and independence bounds](Five-cycle-stability.md) imply
\[
      \rho\ge\sqrt{4/25-8\theta}\ge2/5-11\theta,\qquad
      \alpha\le2/5+7\theta .
\]
Every weighted degree is at most \(\alpha\). Remove from \(H\) all vertices of degree at most \(17/50\), of total mass \(t\). Since \(\alpha-17/50>1/17\) and the mean deficiency is \(\alpha-\rho\le18\theta\), we have \(t\le306\theta<1/1000\). On the remaining set \(S\) with mass normalized to one, \(H[S]\) has minimum degree strictly above \(1/3\) since \((17/50-t)/(1-t)>1/3\).

For an arbitrary true half on rescaled \(F[S]\), also take half of the mass of each deleted vertex. Its added energy in the original graph \(F\) is bounded by \(t(1-t)/4+t^2/8\). Hence
\[
   1/50-\beta(F[S])\le
   \frac{\theta+(21/100)t-(21/200)t^2}{(1-t)^2}
       \le 66\theta=:e .
\]
The same lower bound on the half cost holds in \(H[S]\). It exceeds \(120409/6223392\). The [minimal-index argument](Andrasfai-edit-robustness.md) and the closed degree on \(H[S]\) therefore give a five-cycle homomorphism of \(H[S]\).

Complete this image to five classes on \(S\). Using the lower bound on \(F[S]\), the [ten five-cycle half estimates](Five-cycle-stability.md) show that in the original units each class has mass at most \(A=1/5+20e<203/1000\). The *total* missing edge mass in all consecutive class pairs in \(G[S]\) is at most
\[
       D=5e\,\frac{1/5+20e}{1/10-40e}<1/800 .
\]
Here rescaling back to original units only reduces each bound, and \(G\) contains \(F\).

For any original vertex \(v\), count its neighbours in these five classes. Their total mass exceeds \(1/3-1/1000>332/1000\). Let \(a\) be its largest class-neighbour mass, so \(a>1/16\). The two classes consecutive to this largest class contain at most \(D/a<1/50\) neighbours combined. Indeed all edges from these neighbours to the largest set of neighbours are absent by triangle-freeness. If both remaining classes contained at most \(1/20\), the total would be at most \(A+1/50+2/20<323/1000\), a contradiction.

Thus at least two classes have more than \(1/20\) neighbours of \(v\). Any two such classes must be nonconsecutive because \(D<(1/20)^2\). There are exactly two. Each of the remaining three classes is consecutive to at least one of them. Charge the missing products to one such class each; these are disjoint physical pairs. The total neighbour mass in the three remaining classes is at most \(20D<1/40\). It follows that each of the two large classes has more than \(332/1000-203/1000-1/40=104/1000\) neighbours. Two vertices sharing a large class therefore have a common neighbour, since \(2(104/1000)>A\). Assign each vertex to the label between its two large classes on the five-cycle. Identical or nonadjacent labels share a neighbouring class and cannot be assigned to adjacent vertices. This is the desired homomorphism on all of \(G\).

The proof uses true physical subweights throughout. [Exact scalar comparisons](verify_improved_recognition.py) · [Replay](improved-recognition-replay.json).
