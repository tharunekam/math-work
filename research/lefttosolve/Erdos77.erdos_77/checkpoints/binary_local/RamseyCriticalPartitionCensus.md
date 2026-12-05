# Clique counts forced by the critical partition property

Write R(k,l) for the ordinary two-color Ramsey number. A pivot splice combines an (a+1,l+1)-avoider and a (b+1,l+1)-avoider, each with at least one vertex, into an (a+b+1,l+1)-avoider on the sum of their orders plus one, provided l≥2. RamseyPivotSplice.lean checks the actual coloring. RamseyPartitionSlack.lean iterates it: for t nonempty graphs each avoiding a blue K_(l+1), with sum of red clique numbers at most k, their vertex orders sum to at most R(k+1,l+1)−t. This is a constraint on arbitrary block profiles; the interfaces can all be replaced. A graph d below the maximal avoiding order therefore cannot be partitioned into t≥d+2 nonempty classes having total red clique number at most k.

At maximum order every nontrivial partition U,V and every a+b=k forces a red K_(a+1) in U or a red K_(b+1) in V. The red graph is vertex-Ramsey for each such pair; here vertex colors specify U and V while the edge color of both target cliques is red. The same argument applies with the edge colors exchanged when k≥2. RamseyPartitionSlack.lean checks the finite table statement when vertices are enumerated with U first. RamseyNativeFolkman.lean gives the named SimpleGraph specialization and also permits separate graphs and overlapping sets; it is staged for its own native check. For a,b≥1 the native alternative includes the constant vertex colorings: each red-clique-free class has size strictly below its respective off-diagonal threshold by the finite Ramsey theorem, and adding the two strict bounds contradicts pivot superadditivity and the total cardinality. In particular deleting an arbitrary red-independent set from an order-critical graph leaves a maximum red K_k. Taking a blue maximum clique as that independent set yields disjoint maximum cliques of the two edge colors whenever both cap sizes are at least 2.

## Counting the forced witnesses

Let N be the order. Let f and h count the red cliques of orders r=a+1 and s=b+1. Color all vertices independently; the full cube has 2^N assignments. Each fixed r-clique is contained in the first vertex-color class in 2^(N-r) assignments, and each fixed s-clique is contained in the second class in 2^(N-s). Every coloring has at least one such witness. The all-first coloring contributes at least f total witnesses; the all-second coloring contributes at least h. Thus the overlapping cover gives

    2^N + f + h − 2 ≤ f 2^(N−r) + h 2^(N−s).

RamseyPropertyBCensus.lean proves this exact inequality over integers from the two clique lists' common edge sizes and the all-colorings covering condition. It computes the multiplicity of each monochromatic cylinder and both constant-word overcounts by finite recursion. The property-B counting module itself is graph-independent; the native classification of which graph clique lists fulfill the covering hypothesis is the separate bridge above. In the symmetric case r=s≥2 the red r-uniform clique hypergraph has no proper two-coloring. Consequently f≥2^(r−1)+1: the elementary union bound gives f≥2^(r−1)≥2, and equality would make the positive constant-word correction impossible. This is a necessary lower bound for each edge color.

Sampling exactly m vertices instead gives the finite-population refinement, valid when r≤m≤N−s:

    choose(N,m) ≤ f choose(N−r,m−r) + h choose(N−s,m).

Indeed each r-clique extends to a sample by choosing m−r of the N−r remaining vertices, while a fixed s-clique can lie in the complement of exactly choose(N−s,m) samples. For N even, m=N/2 and r=s this says f≥(N)_r/[2(N/2)_r] with falling factorials. This last refinement is a mathematical double count, with no separate Lean receipt claimed here.

The constraints concern clique multiplicities and critical structure. They do not compare log R(3n,3n) with 3 log R(n,n) or establish convergence of diagonal Ramsey roots.
