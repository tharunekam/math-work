# A sparse half survives a bounded edit to an Andrásfai-mappable graph

Let \(G\) be a finite triangle-free graph with minimum degree at least \(n/3\). Suppose deleting at most \(n^2/25000000\) edges makes it homomorphic to an Andrásfai graph of any index. Then \(G\) contains \(\lfloor n/2\rfloor\) vertices spanning at most \(n^2/50\) edges. The argument actually recovers a \(C_5\) homomorphism of \(G\) if a nearly extremal lower bound and the edit budget together cost at most \(1/25000000\) in normalized units.

Two consequences hold without any minimum-degree assumption. On all finite graphs admitting some Andrásfai homomorphism the only equality graphs for the \(1/50\) sparse-half bound are balanced complete five-cycle blow-ups with even part sizes. A sequence of such graphs with normalized sparse-half minimum tending to \(1/50\) is asymptotically a balanced complete five-cycle blow-up, up to changing \(o(n^2)\) edges and \(o(n)\) class imbalance.

Throughout, \(\beta\) is the normalized fractional physical half minimum, which equals the ordinary bisection minimum at even order and bounds the floor-half minimum from above at odd order. Every argument applies to weighted finite graphs and uses only positive occupied fibres.

## Removing an unused site

Every finite graph admitting an Andrásfai homomorphism has a surjective one into its least possible index. In cyclic labels of \(A_i\), \(N=3i-1\), erase three steps of the cyclic order, the steps from \(0,i,2i\) to their successors. Cumulative retained length gives a map into the cyclic grid of \(N-3\) sites. The only length-\(i\) interval of steps containing two erasures starts at \(2i\) and ends at vertex 1. Every length-\((i+1)\) interval uses at most two erasures for \(i\ge3\), and any longer one loses at most three. Thus both directed lengths of every original edge remain at least \(i-1\), apart from the exceptional pair \(\{2i,1\}\). Deleting vertex 1 therefore gives a homomorphism \(A_i-1\to A_{i-1}\); translate to handle any other missing site. For \(i=2\) deleting a vertex from the five-cycle gives a path and hence a map to \(A_1=K_2\). This proves the asserted minimal-index property.

If an input graph has weighted degree at least \(1/3\) at all its vertices, the image capacities of a surjective map then satisfy all the degree inequalities on its host, even when the graph itself misses some allowed edges. Consequently the [uniform Andrásfai cap](Five-cycle-stability.md) shows that any such input with \(\beta>120409/6223392\) admits a \(C_5\) homomorphism.

## Near equality without a degree hypothesis

Let \(F\) be any graph admitting an Andrásfai homomorphism, with \(\beta(F)\ge1/50-\theta\), where \(0\le\theta\le1/25000000\). Complete its allowed image pairs to a weighted Andrásfai blow-up \(H\) on the same physical vertices. Write \(\rho\) for its ordered edge density and \(\alpha\) for its independence ratio. The [common-seam inequality](Five-cycle-stability.md) gives \(\rho\ge\sqrt{4/25-8\theta}\ge2/5-11\theta\). Razborov's independence bound gives \(\alpha\le2/5+7\theta\), trivially also when \(\alpha<2/5\). Each degree is at most \(\alpha\).

Delete from \(H\) vertices of weighted degree at most \(11/30\), of total mass \(t\). Their individual deficiency from \(\alpha\) exceeds \(1/32\), and the mean deficiency is \(\alpha-\rho\le18\theta\), so \(t\le576\theta\). On the remaining vertex set \(S\) with rescaled unit mass the induced graph \(H[S]\) has minimum degree at least \((11/30-t)/(1-t)>1/3\). A half on \(F[S]\) can be extended by taking half of the deleted mass. The added unordered cost is at most \(t(1-t)/4+t^2/8\le t/4\); this allows arbitrary edges between the two portions. It follows that
\[
 \beta(H[S])\ge\beta(F[S])\ge1/50-\theta-t/4\ge1/50-145\theta .
\]
The displayed positive lower bound permits dropping the rescaling denominator \((1-t)^2\). Since \(1/50-145/25000000>120409/6223392\), the minimal-index argument gives a \(C_5\) homomorphism on \(S\).

Complete this image on \(S\) to its five-part blow-up. Put \(e=145\theta\). The [five-class and ten-half inequalities](Five-cycle-stability.md) apply to \(F[S]\) as a subgraph of this blow-up, since they need only its fractional lower bound and the host partition. Its rescaled class sizes lie in \([1/5-2\eta,1/5+3\eta]\) with \(\eta\le20e/3\). At most \(11e\) normalized edge mass is missing between consecutive pairs: the coefficient \((1/10-6\eta)/(1/5+3\eta)\) is larger than \(5/11\) throughout the stated range. These estimates establish the asymptotic stability claim by adding the discarded mass in any manner to the five classes. At most \(t\) further unordered edge mass can involve those vertices. At \(\theta=0\) the discarded mass and all missing edges vanish and all fibres are equal, giving the equality statement. At odd part size the discrete floor half is strictly cheaper, as in the five-cycle proof.

## Recovering \(G\) itself

Write \(\xi=e(G\setminus F)/n^2\). More generally suppose \(\beta(G)\ge1/50-\varepsilon\) and \(\theta=\varepsilon+\xi\le1/25000000\). Then \(\beta(F)\ge1/50-\theta\). Include the \(t\)-mass discarded above in the five classes arbitrarily, forming \(Q_0,\ldots,Q_4\) on all original vertices. Their masses differ from \(1/5\) by at most \(20e+t\le3476\theta<1/1000\). The missing edge mass in all consecutive pairs in \(G\) is at most \(11e+t\le2171\theta<1/10000\), since \(G\) contains \(F\). These are one-sided estimates; in particular we have not assumed that edges outside the consecutive pairs are absent.

For any vertex \(v\), call a class large at \(v\) if it contains more than \(n/100\) of its neighbours. Two consecutive classes cannot both be large: triangle-freeness would exclude every edge between the two sets of neighbours, exceeding the entire missing-edge budget. One large class and four small ones would account for at most \((1/5+1/1000+4/100)n<n/3\) neighbours. Therefore exactly two nonconsecutive classes are large. Each contains at least \((2/15-1/1000-3/100)n\) neighbours, after subtracting the other large class and the three small classes. Two vertices sharing a large class have at least
\[
      (1/15-3/1000-6/100)n>0
\]
common neighbours there. Thus they cannot be adjacent. Assign each vertex to the unique cycle label whose two neighbours are its two large class indices. Equal or nonadjacent assigned labels share a neighbouring index; hence this assignment is a homomorphism \(G\to C_5\). The claimed sparse-half implication follows by applying this to a putative violation with \(\varepsilon=0\).

## Diffuse full columns now give an exact conclusion

For any min-degree-\(1/3\) cyclic support, deleting its cheapest internal site pair in each fully occupied column opens all directed cycles and gives an Andrásfai homomorphism, as proved in [the circular window note](endpoint/Mixed-support-circular-windows.md). Thus a true sparse half exists if
\[
       \sum_{r\ {\rm full}}\min_a w_{r,a}w_{r,a+1}\le1/25000000.
\]
In particular \(\sum_{r\ {\rm full}}p_r^2\le36/25000000\) suffices. This is an exact statement for each finite instance, including arbitrary unbalanced phases and no restriction on the mass of runs of partly occupied columns. The same reasoning applies to any physical graph of the stated minimum degree mapping to such a support: deleting the corresponding physical edges costs no more and the remaining graph admits the same homomorphism.