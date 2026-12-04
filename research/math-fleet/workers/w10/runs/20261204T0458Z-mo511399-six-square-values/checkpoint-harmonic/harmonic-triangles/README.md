# Harmonic-progression coefficient search for MO511399

Impose 2ac=b(a+c). All primitive positive ordered solutions are a=m(m+n)/g, b=2mn/g, c=n(m+n)/g for coprime 1≤m<n, with g=gcd(m+n,2). This follows by reducing a/c=m/n and enforcing integrality of b. For χ=(n+m)(1+2mnx/g)/(n−m), the original square criterion becomes the congruent-number curve y²=qχ(χ²−1) over the rationals, where q is the squarefree part of mn(n²−m²). Conversely a rational χ returns the candidate

x=g((n−m)χ−(n+m))/(2mn(n+m)).

Its reduced denominator in χ must divide n−m when x is integral. If a coprime triangle pair 0<i<j has ij(j²−i²)=q s², it yields (X,Y)=(qj/i,q²s/i²) on Y²=X³−q²X. Translation by the rational two-torsion permutes the two positive χ ratios j/i and (j+i)/(j−i).

The bounded pilot used n≤220 for the coefficient charts and j≤12000 for the triangle generators. After identifying equal positive torsion orbits, prepare.py greedily chooses points independent modulo twice the group and rational two-torsion via the squareclasses of (X−q,X). The pairs for (0,0) and (q,0) are (−q,−1) and (2,q). These certify lower bounds on rank. For every selected class the augmentation tested each raw orbit, every signed sum of two raw orbits, and the full group-word ball on the selected independent generators. The L¹ radius was 9 for rank lower bounds 1–2 and 7 for ranks 3–4. Every group point included all four two-torsion translates.

The pilot tested 14,725 ordered coefficient charts from 9,453 squarefree areas. Seven charts yielded a positive integer input; each yielded exactly one in the tested point pool. Independent integer square-root checks for the seven triples are in summary.json. The finite collection of source points and group words gives no upper bound on the actual number of solutions on any of the curves. No six-input example was found.

Reproduction from the source directory, using GMP, C++17 and Python, consists of compiling collect.cpp and augment.cpp with optimization, linking augment with gmpxx and gmp, then running

    ./collect 220 12000 triangle-pools.tsv
    python prepare.py triangle-pools.tsv chart-groups.tsv 12000
    ./augment chart-groups.tsv

The two intermediate files are reproducible and their hashes are recorded in summary.json. The group arithmetic include is in the sibling elliptic-search directory.
