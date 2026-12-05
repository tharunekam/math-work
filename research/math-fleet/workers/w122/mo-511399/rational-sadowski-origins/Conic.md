# Rational Pell parameters and the inverse branch-ratio problem

Writing $s=2+m(t+1)$ gives $t=(13-4m-m^2)/(m^2-33)$ on the Pell conic $s^2=33t^2+46t+17$. The finite marked-curve archive and the new integral fibers provide 677 reference branch shapes up to fractional-linear equivalence. An exact inverse calculation determines every rational parameter mapping to one of those shapes. If $q=n/d$ is an ordered branch ratio then
$$
d(3t+1)(4t+1)-n(12t+7)^2(t+1)=0 .
$$
The six ordered ratios are obtained by permuting a triple of finite branch coordinates after adjoining the designated pole. The three finite roots of the Sadowski monic cubic are $-b,-c,-bc$; their ratio $(c-b)/(bc-b)$ yields this cubic. The six values cover all four possible poles through the usual cross-ratio permutations.

Of the 4,059 distinct rational cubics, 4,032 admit a prime at most 109 where the leading coefficient is nonzero and the reduction has no root. Such a prime rules out a rational root. The remaining 27 have an explicitly verified rational linear factor and an irreducible quadratic cofactor, certified by its nonsquare discriminant. The accompanying standard-library checker divides out every claimed factor, verifies every prime and tests every residue in every certificate, then tests $33t^2+46t+17$ for being a rational square. Exactly twelve nonsingular values survive across the 677 shapes. Eleven are the two original and nine newly tested integral parameters. The only nonintegral value is $t=-2/3$, where the scaled monic roots $(-6,6,9)$ translate by $-12$ to the roots $(-18,-6,-3)$ of the archived model $(1,3,6)$.

Restricting to the 412 previously marked source models yields 2,286 distinct ordered ratios. Exactly the original $t=4$ and $t=47$ occur there. This inverse calculation has no parameter-height bound.

## Direct searches beyond the archived shapes

The forward search samples reduced slopes $m=n/d$ with $d>0$ and $\max(|n|,d)\le64$. It removes integral parameters and previously catalogued geometric shapes, and retains the first representative for each remaining geometric shape. For the 4,880 representatives, the three specialized sections at $x=0,4t+1,(21t+13+3s)/2$ and all two-torsion translates yield 3,684,400 abscissas at signed word radius six. The all-rational-origin search covers 344,040,000 prospective pairs, performs 1,365,731 gcd tests, finds 52 edges, and recovers zero normalizations supporting two positive integer marks from these pools.

Among the height-40 slope samples with $\max(|\mathrm{num}(t)|,\mathrm{den}(t))\le70$, the 45 successfully checked independent-rank lists comprise 19 rank-three, 22 rank-four and four rank-five specializations. The latter parameters are $-53/62,-13/37,-67/34,13/8$. PARI returns matching lower and upper rank bounds, together with that many rational independent points in each case. Saturating the 26 enhanced-rank lattices through prime 1000 and reducing the height bases gives 265,166 abscissas at radius eight. The 488,075,040 possible pairs yield zero positive integral two-mark normalizations. Enlarging $t=13/8$ to radius twelve gives 170,611 finite abscissas and 3,638,343,556 possible pairs, again with zero hits.

A separate direct integer search probes beyond the chosen group pools. From 1,893 source shapes at slope height 40, choosing origins among signed-radius-three abscissas constructs 117,366 distinct positive primitive triples. Sorting by largest coefficient, then the middle and smallest, selects 35,000 triples. Each was checked at all positive inputs up to 1,000,000 using modular square sieves and exact GMP square tests. Six triples have one positive square input, and the other 34,994 have zero within that range. The exact inputs and square roots are in the direct-scan ledger. Points and inputs outside these finite searches remain open.

Run the independent inverse certificate audit with Python alone.

    python audit_certificates.py

The forward searches use the adjacent [branch-origin packet](../sadowski-branch-origins/Research.md), C++20, GMP, Python/SymPy, and PARI/GP 2.17 for ranks and saturation. Build its pair extractor with the instructions there. Then run the following commands in this directory. Set PARI_GP if gp is outside PATH.

    python rational.py 64 6
    python rank.py 40 70
    python jumped.py small-ranks-40-70.json 8
    python jumped.py small-ranks-32-25.json 12 13/8
    python direct_origins.py 40 3 35000 1000000
    python inverse.py
    python inverse_all.py

The reference shape file is sufficient for the forward and inverse replays. The source-harvesting code in rational.py also reconstructs its contents from the earlier source archives and the eleven integral parameters.
