# Five-slot replacement gain from small-cluster rigidity

Let A be a finite original globally diameter-minimizing one-separated configuration with diameter D>0. Let T be a vertex cover of its diameter graph. Fix a unit triangular lattice Lambda. Take pairwise disjoint original subsets S_i of A minus T, and assume:

* All their lattice conflict neighborhoods N_i={lambda:dist(lambda,S_i)<1} are contained in the interior of conv(A).
* N_i are pairwise disjoint, and no N_i site is within strictly less than 1 of any original site of A minus (T union all S_i).
* Each S_i has distinct lattice labels at displacements below M0 from VACANCY-CLUSTER-RIGIDITY.md, and at least one displacement is nonzero.

For each i, labels belong to N_i. The integer gain g_i=|N_i|-|S_i| is the vacancy count of the finite replacement packing. If its vacancies contain adjacent sites then g_i>=2. Otherwise independence plus the small-cluster rigidity theorem forces a distance-two component of at least five vacancies, hence g_i>=5.

Write a for the number of chosen subsets with adjacent vacancies, and b for the number with independent vacancies. Necessarily
    2a+5b <= |T|-1.
Indeed, if the gains sum to at least |T|, remove T and all S_i and insert the union of N_i. This is one-separated: inserted sites are distinct on a common lattice, they do not conflict with retained originals by hypothesis, and retained originals were one-separated. It has at least |A| sites. Retained-original pairs are strictly shorter than D because T covers the diameter graph; any pair involving an interior lattice site is strictly shorter than D, since for any fixed y in conv(A) the maximum distance D cannot be attained at an interior point (move a sufficiently short distance away from y inside the hull). All these finitely many pairs thus have maximum strictly less than D. Select |A| sites. If the official problem requires attained minimum distance exactly 1 rather than >=1, uniformly rescale down by the new minimum distance (which is >=1). This is a genuine strict global shortening, a contradiction. In a collinear hull there are no qualifying neighborhoods, so the nontrivial case has nonempty two-dimensional interior.

The nonzero-displacement condition holds, for example, if S_i contains both endpoints of an original nonunit almost-unit edge with length <=1.05: at M0 sufficiently small, its labels are nearest neighbors, and if every displacement were zero its length would be 1. One can shrink M0 without changing the rigidity theorem. Thus if many disjoint matching edges can be allocated to separately compatible independent-vacancy clusters, each such cluster costs five slots of any diameter cover. The theorem counts clusters, not matching edges: there is no bound here on the number of matched edges that fit inside one cluster. The common-phase label and conflict-neighborhood hypotheses have not been proved for arbitrary original optimizers. No root proof or Lean acceptance is claimed.
