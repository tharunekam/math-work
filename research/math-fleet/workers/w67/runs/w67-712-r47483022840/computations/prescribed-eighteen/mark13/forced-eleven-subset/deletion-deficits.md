# Deficits under further old-vertex deletions

For a hypothesized eighteen-point family with 484 ordinary triples and pair codegree 13, use N, O, e_i and λ_ij as in the high-ancestor proof. Give common and mixed pairs ceiling 10, outsider pairs ceiling 9, and define d_ij to be the ceiling minus λ_ij. These are nonnegative integers.

For any set T of k old points containing r outsiders, let e(T) be its total degree excess, D(T) its sum of pair deficits, and A(T) its number of ordinary triples. Inclusion–exclusion gives the following exact number of edges after deleting T.

    484 − 80k − 2r + 10 binom(k,2) − binom(r,2) + (k−2)e(T) − D(T) − A(T)

Indeed each surviving edge can be counted by subtracting the incident degrees of points in T, restoring each deleted pair codegree and subtracting the entirely deleted triples. Every degree excess in T reappears k−1 times in the pair terms. The original distinguished pair then has codegree 13−k+r.

For k=3 the exact marked caps on the remaining fifteen vertices, in order r=0,1,2,3, are 274,272,269,265. They coincide with the displayed expression's constant term, giving D(T)+A(T)≥e(T) for every old triple.

For k=4 the fourteen-vertex caps are 220,219,217,214. The constant terms are 224,222,219,215. This gives D(T)+A(T)≥|T∩N|+2e(T) for every old four-set. In particular the graph on N whose edges are the tight pairs λ_ij=10 is K4-free. Four mutually tight common points would require four ordinary triples on those points, contrary to tetrahedron-freeness. A triple of mutually tight old pairs with positive total excess must be ordinary and its excess is exactly one.

Each tight pair {x,y} of common neighbours with e_x=0 gives a saturated marked (16,334,11) parent after both deletions, and a saturated (17,404,12) parent after the first. The expression at k=3 quantifies the one-step deficits inside every such sixteen-point parent. These conclusions do not require an ordinary isomorphism classification of all 334-edge families. The fourteen- and fifteen-point spectra and physical witnesses are at R/computations/prescribed-fourteen-fifteen, README Git blob e5cac54cd7335a7e4391cd574d220996cb2078ea.
