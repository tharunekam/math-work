# Moving both sides of two fixed positive four-cube rectangles

The following four-root cores are written as rows of cube roots. The horizontal and vertical gaps use their own cube rescaling of the Fermat models X³+Y³=d.

| Input | Two scaled rows | Horizontal rank-one gap | Vertical rank-two gap |
|---|---|---:|---:|
| 35/34 | (416885,526388), (931362,958755) | 3571 | 735444421661375803 |
| 5/2 | (881340,2203350), (1227637,2280637) | 117 | 1165572812023059853 |

Both horizontal curves have torsion zero and exact rank one. The generators H=(35,−34) and (5,−2), respectively, are primitive. The respective a priori index caps 9 and 6 from global/fixed_t_heights.py leave prime divisors 2,3,5,7 and 2,3,5. The projections at good primes 11,5,29,41 and 17,5,29 rule them out individually. The vertical groups have full basis P,Q given by the two displayed columns as signed Fermat pairs (larger cube root,−smaller cube root). Their exact 3-descent rank upper bounds, positive rank-two Gram matrices and full-group saturation index one are proved in global2/third_gap_full.md. Thus any positive 3×3 expansion of either fixed rectangle, as an embedded additive 2×2 subrectangle without reorienting its existing entries, uses some jH for its new row and mP+nQ for its new column. The indices j,m,n range over all integers.

If the upper-left root is b and s is the fixed row-curve scale, denote the two Fermat coordinates of jH by (h',−h), of mP+nQ by (z,−v). The new corner must be a rational cube with value

    (s h)³+v³−b³.

When it is a cube, all nine roots are tested for positivity and distinctness and the four independent additive identities directly verified. No maximum-height assumption is imposed on the new row, column, or corner.

The signed coefficient box |j|≤1200, |m|,|n|≤400 was exhausted for each rectangle. The j values 0 and both signs of the two already represented row indices were omitted: positive-sign repeats a row or negative-sign gives both coordinates with wrong sign, with the role of the signs reversed when the original index is negative. Likewise, when |m|+|n|≤1 the column is infinity, one of the original columns, or its sign-incompatible negative. There remain 1,537,264,016 signed triples in each box.

For every remaining triple a simultaneous sieve used the first 76 eligible primes p≡1 modulo 3 with good reduction and valid scales. A finite Fermat lower-root cube is calculated with (Y−36d)/(6X) on the corresponding Mordell model; if either subgroup element is at a Fermat pole, all resulting cube tests at that prime are allowed. This conservative convention ensures no rational witness can be discarded at a pole. Otherwise reducing the corner identity gives a necessary cubic-residue check including zero as a cube. Packed bitsets organize the horizontal index choices without changing their mathematical conditions. No triple survived either box. Independent rational arithmetic confirmed the eight ordinary controls per core. A separate direct rational calculation in |j|≤7, |m|,|n|≤4 also found no nondegenerate cube, with no modular filtering.

This is a finite result on two exact full Mordell–Weil products. The full group descriptions do not restrict the integers to any box, and the calculation does not exclude larger indices.

Run from cube-research/global_after6.

    python cores.py
    LD_LIBRARY_PATH=../elliptic/runtime/usr/lib/x86_64-linux-gnu ../elliptic/runtime/usr/bin/gp -fq -s 128M horizontal_ranks.gp
    g++ -O3 -march=native -std=c++20 product_sieve.cpp -o /tmp/cube-rank-product
    /tmp/cube-rank-product local_35_34.tsv 1200 400 2 76 > product_35_34.log 2>&1
    /tmp/cube-rank-product local_5_2.tsv 1200 400 3 76 > product_5_2.log 2>&1
    python verify.py

The preliminary periodic-quotient files, if present, are an investigation only. Any finite congruence filter alone leaves arithmetic progressions through degenerate controls, so cannot prove an all-index exclusion.
