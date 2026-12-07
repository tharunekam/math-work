# A one-sided edit neighbourhood of the closed-degree theorem

Let \(G\) be a finite triangle-free graph with normalized unordered edge mass and physical half minimum \(\beta\). Suppose that after deleting edges of total mass at most \(\xi\), it becomes a spanning subgraph \(F\) of a triangle-free graph \(H\) on the same physical vertices whose minimum degree is at least \(1/3\). The additional edges needed to obtain \(H\) from \(F\) may have arbitrary mass.

* Without **any** degree assumption on \(G\), every ordinary such graph with \(\xi\le1/25489800000\) has a sparse floor half.
* For positive real vertex weights, suppose \(\beta(G)\ge1/50-\varepsilon\) and \(\theta=\varepsilon+\xi\le1/800000\). If \(\delta(G)\ge3/10+155\theta\), **\(G\) itself maps to the five-cycle**. Every near-extremal graph in this range has the five-class size and missing-edge estimates with its own deficit \(\varepsilon\). The threshold \(3/10\) and the need for a term of linear order in \(\theta\) are sharp for this homomorphism conclusion.

## The partition inferred from the original half lower bound

Every half in \(F\) has cost at least \(1/50-\theta\). Hence the same is true in \(H\), and the [closed one-third inverse theorem](Closed-one-third.md) gives a five-cycle partition that is valid on all of \(F\). In fact the remaining proof needs only such a partition on \(F\), so both conclusions apply directly if deleting the stated mass merely makes \(G\) five-cycle-mappable.

The [five-part estimates](Five-cycle-stability.md) applied directly to \(F\) show that its class weights differ from \(1/5\) by at most \(b=20\theta\) and that its total mass missing between consecutive classes is at most
\[
           5\theta\,\frac{1/5+20\theta}{1/10-40\theta}\le11\theta=D.
\]
Any further edge in \(G\) that lies outside the five-cycle classes belongs to the deleted set. Thus the total edit distance to this possibly slightly unbalanced complete five-cycle is at most \(11\theta+\xi\).

For the degree-free statement it suffices to treat \(\beta(G)\ge1/50\), so use \(\theta=\xi\). In Definition 4.1 of Norin and Yepremyan, the partition shows that \(G\) is \(20\xi\)-approximated by the five-cycle. Their Theorems 4.4, 4.8 and 5.5 yield a sparse half for every such approximation of error at most \(1/35700^2\). Indeed in the proof of Theorem 4.8, use \(\alpha=1/50\), \(k=5\), so the required disturbance parameter may be \(1/5100\); the proof of Theorem 4.4 allows \((k+2)\sqrt{\delta}\le\min(1/k,1/5100)\). This gives the stated one-sided threshold \(1/(20\cdot35700^2)\). [Norin and Yepremyan, *Sparse halves in dense triangle-free graphs*, Sections 4–5](https://arxiv.org/pdf/1311.5818).

## Sharp asymptotic degree for recovering a homomorphism

When \(\theta=0\) the five class estimates already give exact equality on \(F=G\). Otherwise put \(\tau=\sqrt D\). At a vertex \(v\), two consecutive classes cannot both contain more than \(\tau\) of its neighbours, since all of the intervening edge product would be missing. If at most one class contains more than \(\tau\), the degree is at most \(1/5+b+4\tau<3/10\). Exactly two classes therefore contain more than \(\tau\); their labels are nonconsecutive. Each has neighbour mass at least
\[
                3/10-(1/5+b)-3\tau>11/125 .
\]
Every other class is consecutive to one of these two. Charge the neighbours in that other class to one such large class. Triangle-freeness omits all the products, each involving a different pair of classes. Thus the total mass among the other three classes is less than \(125D/11=125\theta\) when positive, and is zero otherwise. The two main classes each contain more than \(\delta(G)-(1/5+b)-125\theta\) of the neighbourhood. With \(\delta(G)\ge3/10+155\theta\), this gives more than \((1/5+b)/2\). Two vertices sharing a large class therefore have a common neighbour and are nonadjacent. Assigning each vertex to the unique label between its two large indices defines a homomorphism on the original \(G\).

## A family showing the derivative-order obstruction

Start with a complete five-cycle of equal class weights \(w=(1-2t)/5\), where \(0<t<1/12\); add adjacent vertices \(u,v\), each of mass \(t\). Give \(u\) the entire class 4 and half of class 1 as neighbours, and give \(v\) the entire class 3 and the complementary half of class 1. The graph is triangle-free. All base vertices have degree at least \(2w\) and the two exceptional degrees are exactly \(3w/2+t=3/10+2t/5\), the minimum. Every map of the base to the five-cycle fixes its five classes up to a common automorphism: a transversal maps bijectively, and a twin must take the unique common neighbour of the two fixed adjacent-class labels. Hence the required images of \(u,v\) are 0 and 2, incompatible with their edge. Deleting this one edge costs \(t^2\), and filling the permitted five-cycle pairs gives a triangle-free completion with minimum degree at least \(1/3\) for all sufficiently small \(t\).

Every true half contains at least \(1/2-2t\) base mass. The exact balanced-cycle profile on \([2/5,3/5]\) gives an unordered cost from the base alone of at least \((1-2t)(1/50-6t/25)\ge1/50-7t/25\). Thus the hypotheses hold with \(\xi=t^2\), \(\varepsilon=7t/25\) and \(\delta(G)-3/10=2t/5\). Along rational \(t\to0\) these are genuine finite blow-ups. A threshold \(3/10+o(\varepsilon+\xi)\) would falsely force a five-cycle map on this family. The example concerns recognition; its low-cost halves remain compatible with the sparse-half theorem.

[Exact comparisons and example replay](verify_one_sided_edit.py) · [Receipt](one-sided-edit-replay.json).
