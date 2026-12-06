# Exact score-profile restriction for the last weighted rank-seven orbit

This is conditional work on the regular 2187-point translation model, not the registered root theorem. In LAST-WEIGHTED-ORBIT.md the sole remaining weighted fourteen-residue rank-seven orbit has graph14-4 representative 3 with the two weight-two coordinates 7 and 8. Let R denote its 14 weighted residue points (weights 4:7, 2:2, 5:5); there are exactly 17 additional weight-three points. The short cap property excludes R and every nonresidue point on any secant of R from their possible positions. The remaining candidate set X has 897 points in PG(6,3).

For every hyperplane h, put r(h)=sum of the weights of its residue points and let H(h) be its eligible weight-three points. By the established identity W(h)=24+3A(h), the indicator vector x of the seventeen weight-three points satisfies
```
sum_{p in H(h)} x_p >= max(0,ceil((24-r(h))/3)).
```
There are eight residue-free hyperplanes F. Define the score of p as the number of these containing p. The six score classes 0 through 5 have sizes 29,168,280,280,84,56. If n_i counts selected points of score i, then sum_i n_i=17 and sum_i i*n_i>=64 because each of the eight hyperplanes needs at least eight selected points. These two necessary conditions permit precisely 1332 nonnegative integer profiles.

The weighted residue cap is preserved by the eight explicitly listed signed coordinate permutations in verify-score-profiles.mjs. The script checks preservation, closure, identity and every induced candidate orbit. There are 128 orbits. Average the indicator over this finite group: the result is a real vector with constant value t_o in [0,1] per orbit o, preserving every hyperplane lower bound, the profile and the cap line constraints. In particular the three points (1100011),(1100111),(1100211) (coordinates in F3) are collinear with residue e_4 (zero-based), so their sum is at most one. No assumption that the actual design is symmetric is made.

## Seven exact inequalities

Each cut contains nonnegative hyperplane coefficients y_h, a nonnegative coefficient l on the specified line upper bound and six coefficients c_i on the exact score-count equations. For each orbit o define
```
a_o = |o| c_score(o) + l |o intersect L| - sum_h y_h |o intersect H(h)|.
z_o = max(0,-a_o).
B = l - sum_h y_h max(0,ceil((24-r(h))/3)) + sum_o z_o.
```
Multiply the hyperplane lower bounds in negative form by y_h, add the line upper bound, the six score equations with coefficients c_i, and the orbit upper bounds t_o<=1 with coefficients z_o. Every column a_o+z_o is nonnegative. Consequently the weighted right side B+sum_i c_i n_i must be nonnegative. The verifier constructs all columns and correction coefficients using exact bounded integer arithmetic; no numerical solver is trusted for these inequalities. The seven pairs (B,c) are:
```
-1653193  195531 111732 111732  94972 111732  61453
-1726308  121353 132771 142299 115687 102296  89158
-1699197  115989 147501 137881 114993  97744  98408
-1697641  115815 148444 132867 115446  98024  96180
-1687284  111683 152022 133722 115249  96775 100301
-1635555  139494 124455 129032 112685  94377 113993
-1721567  128093 119637 138428 120106 104134  86752
```

The exact replay independently regenerates 897 candidates, the eight free hyperplanes, the signed permutation group, its 128 orbits, all 896 certificate columns and the entire 1332-profile domain. It reports 1214 excluded and 118 remaining. The separate Python discovery and standard-library verifier tested 417 profile-specific infeasibility certificates and 53376 orbit columns after preliminary score cuts; compacting their inequalities produces exactly the same 118 survivors even when starting from the larger 1332-profile domain. The Node verifier is self-contained and outputs the full surviving profile list.

Published executable source and its verified commit: 06fa3901ac2d4679f4b81a0c3b381e268baa84e4 (blob 4db98a78496d413c6929d07ea4b62cca2f84630a). Reproduce with `node verify-score-profiles.mjs`. The source was executed as an independent JavaScript integer calculation before being committed, and fetched back at its immutable commit with equal bytes. The remaining 118 profiles satisfy these necessary inequalities only; none is asserted to be a construction. This result excludes no other histogram or rank pair. No construction intervals or competing worker assignments were changed.
