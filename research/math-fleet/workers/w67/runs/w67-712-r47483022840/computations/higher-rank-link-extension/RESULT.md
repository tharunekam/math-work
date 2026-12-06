# Lower-rank clique-free links improve finite blow-ups at every rank r ≥ 4

Write ex(n,r,k) for the registered extremal number and d(k,r) for its density. For k>r≥4 and n≥1, the following finite-order correction uses an independently optimized problem at rank r−2.

    d(k,r) nʳ ≥ r! ex(n,r,k) + (r!/2) n ex(n−1,r−2,k−2).

At a finite clone size t≥1 the underlying count is

    ex(nt,r,k) ≥ tʳ ex(n,r,k) + n · choose(t,2) · tʳ⁻² · ex(n−1,r−2,k−2).

Take an extremizer H on n base colours. For each i take an (r−2)-uniform (k−2)-clique-free extremizer Lᵢ on the other n−1 colours. Use t vertices of each colour. Accept an r-set with distinct colours exactly when its colour set is in H. Also accept an r-set having one pair of colour i, with r−2 distinct companion colours forming an edge in Lᵢ. Deny the other multiplicity patterns.

Suppose a k-clique has a repeated colour, and fix two of its vertices of that colour i. Every (r−2)-subset of the remaining k−2 vertices extends these two to an accepted r-edge. Its companion colours are distinct and form an edge of Lᵢ. Since 2≤r−2≤k−2, every pair of remaining vertices belongs to one of these companion sets. Thus the remaining vertices themselves have pairwise distinct colours. Their images would form a (k−2)-clique in Lᵢ. A clique with distinct colours would project to H. This proves clique freeness.

Each edge of H contributes tʳ sets. For each repeated colour, choose its two clones, its edge in Lᵢ, and each companion clone. These choices yield distinct sets, giving the finite count. Divide by choose(nt,r), let t grow for fixed n, and use choose(nt,r)/tʳ → nʳ/r! and choose(t,2)/t² → 1/2.

In particular the lower limit of (d(k,r)nʳ−r! ex(n,r,k))/nʳ⁻¹ is at least choose(r,2)d(k−2,r−2). For r=4 and k=5, the graph link is triangle-free. Mantel's exact extremal count gives d(5,4)n⁴ ≥ 24 ex(n,4,5) + 12n floor((n−1)²/4). This corrects the ordinary blow-up lower bound by a cubic term.

The candidate Lean modules construct the permitted family, count its paired edges, transport optimal links, and derive the finite and limiting inequalities for n≥2. The native multiplicity checker covers all 19,649 equality types across 4≤r<k≤8 and checks 48,344 potential cliques in nine labelled test families. The individual checker receipts record kernel status. The construction gives a lower bound at finite order and leaves the requested limiting values open.

## Finite convergence estimate

The lower-rank edge proportion at n−1 is at least its limiting density d′=d(k−2,r−2). Use this in the correction and write (n)ⱼ for the falling factorial. For n≥r,

    0 ≤ ex(n,r,k)/choose(n,r) − d(k,r)
      ≤ [d(k,r)(nʳ−(n)ᵣ) − choose(r,2)d′(n)ᵣ₋₁] / (n)ᵣ.

The first-order coefficient in this upper estimate is choose(r,2)(d(k,r)−d′). This follows by expanding the two falling factorials at fixed r. The Lean module LinkExtensionError expresses the finite inequality with denominators cleared.
