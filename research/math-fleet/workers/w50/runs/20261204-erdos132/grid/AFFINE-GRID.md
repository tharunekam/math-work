# Every subset of every nondegenerate affine four-by-four square grid

With n from 5 through 16, the minima of the number of rare lengths, over all n-point subsets and all invertible real affine maps of {0,1,2,3}², are respectively

    2, 2, 2, 3, 3, 3, 2, 3, 3, 3, 4, 5.

The corresponding minimum at four points is one. The eleven-point minimum shows the requested two lengths can be sharp in this family after the known seven-point example. These are finite-family results for a continuously parametrized class, independently of the literature-based argument for unrestricted point sets in FINITE-CASES.md.

Translation has no effect. After an invertible real linear map, squared length of a displacement (x,y) is Ax²+Bxy+Cy² with A>0 and B²<4AC, and every such form occurs. Common positive scaling preserves all multiplicities. Identify opposite displacements using their triple (x²,xy,y²); 24 triples occur. Distinct triple lengths coincide precisely on the projective line normal to the difference of those triples. A line with normal (u,v,w) meets the positive cone exactly when uw<v²: the symmetric matrix with diagonal (u,w) and off-diagonal v is indefinite exactly then, and its trace-pairing with positive definite matrices can vanish exactly in that case. There are 180 feasible lines.

At an intersection of two such lines, all squared-length classes are obtained with the Gram triple equal to their cross product, with sign chosen positive. For a generic position on just one line it suffices to check one feasible intersection on that line. For a form on no line, any feasible intersection suffices. Indeed for any *fixed* subset, a specialization adding length coincidences can only weakly decrease its rare count: any class formed by merging nonempty classes is either common, or counts once in place of at least one previously rare class. The script asserts that every line contains at least one positive intersection. Hence the global minima are realized at pairwise intersections in the positive cone. Exchanging the axes and reflecting one axis preserve the board as a set up to translation. After these symmetries precisely 1,002 normalized Gram triples remain.

For each form, the C++ program enumerates all 65,536 point masks in Gray-code order and incrementally updates the unordered-pair counts of each squared length. It saves an attaining Gram triple, row-major mask and full squared-length spectrum for each n. It checks that the recorded multiplicities add to n(n-1)/2. This is 65,667,072 form/mask combinations, including the empty mask for each form. The conclusion excludes a counterexample in any of these grids. It does not constrain sets outside the specified family.

Reproduce from this directory:

    python3 gram_forms.py 4 > /tmp/erdos132-gram4
    c++ -O3 -std=c++17 grid_minima.cpp -o /tmp/erdos132-grid
    /tmp/erdos132-grid 4 < /tmp/erdos132-gram4 > /tmp/erdos132-grid.txt
    diff -u grid4-results.txt /tmp/erdos132-grid.txt
