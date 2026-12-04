# Reconstructing columns from three Fermat ratio curves

Take A=39331, B=980317, C=191611 and d=ABC. Each possible ordered projective column (1,r,s) in this gap class gives one point each on the Fermat curves E_A, E_B and E_C, where E_j has equation y²=x³−432j². Their respective ratios R=(y+36j)/(y−36j) are r,s,s/r. Conversely, two source points giving r,s determine the third source uniquely when (s³−r³)/(Cr³) is a rational cube. Thus every triangle is a multiplicative relation among these three images. The explicit weighted pivot and column point of each triangle are the other two projections in triangle-genus.md.

The projected-pair search permits every point on the third Fermat curve and both weighted projections; only the coefficients of the first two points are bounded. It fixes the three *classes* of the gaps between rows. The row-gap ratio, the scale of each row gap, the choice of pivot, the possible other columns and the gap separating any two columns can all vary. The earlier full_product.md searches for an extension of a fixed four-root rectangle along its perpendicular directions. Those rectangles have gaps 3571 and 735444421661375803, or 117 and 1165572812023059853. The present search concerns a whole surface of columns from three specified single-axis curve classes.

For a numerical reconstruction from any resulting positive ratios, the column can be scaled to

    (1,r,s) / |cube_root((r³−1)/A)|.

The first pair of rows then has gap +A or −A. Three resulting columns with the same h=(s³−r³)/(s³−1) and same gap sign automatically have equal cube differences between other pairs of rows. Testing every resulting triple for positivity and global distinctness produces the required 3×3 cube-grid input. The exact verifier is invoked on a full candidate.

Both E_A and E_B have full saturated free bases of rank four and zero torsion, certified in global_after6/high_incident_basis.log and high_incident_sat.log. The search uses all nonidentity points of each in [−8,8]⁴. There are 83,520 points per curve and 6,975,590,400 pairs. At each good prime the ratios r,s determine s/r and the two projective values h,k=h/r³. We test s/r against the entire reduced rational group on E_C. We test h,k against the entire reduced weighted coset P₀+K, justified by their common class [8AC²]. A projective coordinate 0/0 contributes no restriction. On a Fermat curve reduction at O gives ratio 1. At a weighted O, the b-coordinate is infinity. All local checks use exact finite-field arithmetic.

Only four pairs survive all 36 useful primes through 397. All four are genuine positive triangles. They represent the original columns (81,145,300) and (456,460,495) and their coordinatewise reciprocals. Simultaneous inversion exchanges h and k, so the two reciprocal triangles now have different pivots. Three triangles with a common pivot do not occur in these boxes.

The separate offset-coordinate search uses the three Fermat curves together with an independent point on the 3-isogenous weighted curve. For a kernel offset Q, let (X,Y) be its unique rational dual-isogeny preimage on y²=x³−432d². The numbers r=(Y+36d)/(3X), s=(Y−36d)/(3X) have cubes y(Q)+4d and y(Q)−4d. Thus their finite-field roots are determined at split primes as well. They give the precise slope cubic for Q in shift-class-rigidity.md. Replacing the pivot with P±T, T=(0,4d), preserves the offset Q and changes the initial class c=(AC)² into c/h₀² and c/(1−h₀)² where h₀=b(P₀). These have source twists 191611 and 39331 after the cube-free normalization. For each reduced pivot and offset we check that all three ordinate images occur in the reduced groups of the full Fermat bases. At an undefined dual-kernel reduction the procedure allows every first source value. The ordinary finite pivot, infinite slope and infinite ordinate are treated projectively.

With the first nonzero coefficient of the offset positive and the four absolute coefficients at most 2, there are 312 offsets. Independent first-source coefficients from −8 to 8 give 83,521 choices. Only the two original edges survive in 26,058,552 offset-source combinations. Neither the pivot nor the other two source points is bounded. Exact inversion checks both solutions on each chord, gives two edges sharing the known pivot, and records their directions in the full weighted kernel.

To reproduce either run from this directory:

    python triangle_tables.py 8 397 /dev/shm/triangle.bin > triangle_8_397.tables
    c++ -O3 -std=c++20 triangle_sieve.cpp -o /tmp/triangle
    /tmp/triangle /dev/shm/triangle.bin > triangle_8_397.survivors 2> triangle_8_397.search
    python triangle_verify.py 8 397 > triangle_8_397.verify

    python moving_edge_tables.py 2 8 401 > moving_2_8_401.tables
    c++ -O3 -std=c++17 moving_edge_sieve.cpp -o /tmp/moving
    /tmp/moving moving_2_8_401.bin > moving_2_8_401.survivors 2> moving_2_8_401.search
    python moving_edge_verify.py 2 8 401 > moving_2_8_401.verify
