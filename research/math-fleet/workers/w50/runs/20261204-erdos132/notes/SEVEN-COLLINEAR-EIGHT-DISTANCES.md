# Seven collinear pins in an eight-distance planar set

Any finite planar set with at most eight positive distances and seven collinear sites has **at most nine sites**. This bound is sharp both on a line and off it. In particular every line contains at most six sites in a potential order-seventeen counterexample.

## Classifying seven marks

Order the seven collinear sites and reflect or translate the line as needed. Let k be the number of positive distances they determine, necessarily 6, 7, or 8. Order their lengths L_1<...<L_k; put L_0=0. From the leftmost mark the coordinates of the other six marks are distinct members of this list and include L_k. Enumerate their increasing indices. In each successive upper-triangular row of the distance table the lengths strictly increase, remain less than the coordinate of the right-hand mark, and satisfy L_b-L_a=L_c. The checker enumerates the increasing indices in each row and imposes its linear identities on the positive gap variables L_j-L_(j-1). A row of one weak sign with some nonzero coefficient is impossible. Exact primitive integer row reduction accounts for dependent equations. When the nullspace has dimension one, normalize the resulting ruler and verify directly that exactly the selected length set occurs. There are no positive-dimensional unresolved leaves. This yields respectively 1, 4 and 17 normalized rulers up to reflection. The receipt contains every ruler and all branches with more than one free variable would have been retained for inspection.

## Extending the rulers

Any other site has at most 8-k new squared spokes. A circle about the site contains at most two pins on the given line. Consequently at least 7-2(8-k)≥3 spokes have old squared distances. Choose two different such pins A,B and their squared values r,t. The Cartesian coordinate parallel to the line and the squared perpendicular displacement are
     
    x=(r-t+B²-A²)/(2(B-A)),     h=r-(x-A)².

Enumerate these rational pairs and retain those with h≥0 and at most 8-k fresh squared spokes. All twenty-one rulers except the seven-term unit progression force all sites to lie on the pin line. A collinear set with eight distances contains at most nine sites by measuring from its leftmost point.

For the unit progression 0,...,6 the only off-line pairs (x,h) are (5/2,15/4), (7/2,15/4), and (3,16). The first two use exactly the two fresh squared distances 6 and 10. The last uses 17 and 20. Any additional site on the line needs at least the fresh square 49, so none may coexist with an off-line site. In the first palette the two opposite heights at the same abscissa are separated by squared distance 15, which is unavailable. Thus at most two off-line sites are allowed. In the second palette the opposite heights are separated by squared distance 64, also unavailable. This proves the bound. Seven consecutive integer pins together with (5/2,√15/2) and (7/2,√15/2) attain nine, as do nine consecutive collinear integer points. Up to similarity/reflection the noncollinear nine-site examples use the two indicated abscissas with either equal or opposite choices of height; both separations use an old squared distance (1 or 16).

The proof relies only on real Euclidean coordinate identities and the included finite exact enumeration. The eight-distance cardinality bound and equality examples are ordinary results pending stock Lean assembly.
