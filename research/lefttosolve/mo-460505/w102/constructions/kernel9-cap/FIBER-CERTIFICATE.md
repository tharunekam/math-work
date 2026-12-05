# Small fiber certificate for the rank-two kernel obstruction

This is a third independent exact check of the cap bound in README.md, using an algebraic quotient rather than an orbit-hypergraph DFS. It applies to the field normal form proved there, not to the unrestricted existence theorem.

Write a chart point as (h,u) in F_27^2 and its orbit label as (r,c), where r=u mod U with U=span_F3(1,a), c=h-u^2/2, and a^3=a+1. For three collinear affine chart points their u-coordinates satisfy u1+u2+u3=0, and their h-coordinates satisfy h1+h2+h3=0. Substituting h_i=c_i+u_i^2/2 gives c1+c2+c3=-(u1-u2)^2 because (u1^2+u2^2+(-u1-u2)^2)/2=(u1-u2)^2 in characteristic three.

The r-labels either all agree or are all distinct. In the first case u1-u2 ranges over U; in the second case it ranges over one of the two nonzero cosets a^2+U, -a^2+U, which have identical square sets. Define F0=-U^2 (including zero) and F1=-(a^2+U)^2. In integer ternary labels F0=[0,2,18,23,26] and F1=[6,7,8,10,14,17,19,21,24]. Within each fiber, two different labels cannot differ by an element of F0 union -F0: a collinear triple with one label twice and the other once would occur, since the required nonzero u-difference is available. Three distinct labels cannot sum to an element of F0. One label from each of the three different fibers cannot sum to an element of F1.

The within-fiber tests are translation invariant. Enumerating subsets containing zero gives 18 admissible anchored pairs, 84 triples, 92 quadruples, and no quintuple. Thus each fiber has at most four labels. Any set of at least ten labels contains a pattern (4,4,2) or (4,3,3), after permuting fibers. Translate the first two fibers separately to contain zero and compensate the third by the negative sum of the two shifts. This preserves cross sums and within-fiber constraints. For each anchored pair A,B, the third fiber must avoid F1-(A+B). Every one of 8,464 anchored (4,4) pairs leaves at most one allowable label; every one of 7,728 anchored (4,3) pairs also leaves at most one. Both patterns are impossible. This proves the maximum is at most nine, using only small Cartesian products, not the earlier global search.

Python 3.13.5, command python fiber-certificate.py, exit zero on 2026-12-05 UTC. SHA-256 9b101c522993d3e16c626f47c6af4940e4be12721d47ae0d0b1bd101f66e82ab.

    F0 [0, 2, 18, 23, 26] F1 [6, 7, 8, 10, 14, 17, 19, 21, 24]
    anchored [(1, 1), (2, 18), (3, 84), (4, 92), (5, 0)]
    cross 4 4 2 pairs 8464 available histogram {0: 8160, 1: 304} compatible triples 0
    cross 4 3 3 pairs 7728 available histogram {0: 5340, 1: 2388} compatible triples 0

This is not a Lean-kernel verdict. The three exact finite algorithms establish the same conditional obstruction. No active construction interval is retired.
