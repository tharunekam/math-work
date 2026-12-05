# Many exact triangular inputs for the two prescribed ends

Let k≥5 and j=2(10^k−1)/3. Choose h,l≥1 with l≥2 and h+l≤k−2.
There are at least

    3^(floor(h/2)+floor((l−2)/2))

distinct triangular inputs of length 2k+1 whose adjacent-difference number begins with
h twos and ends with l ones. For each k, all these inputs share the same triangular comparison target T(j).
Choosing h+l=k−2 yields agreement at almost half its positions. Both the target
and the size of the constructed family vary with k. Membership in A087597
requires equality at every position.

For the high input prefix start at 5 and allow every walk of h steps of size two on
the five odd digits 1,3,5,7,9. These walks start at the center of a five-vertex path.
After two steps the counts at the two ends and center, in order, are (1,2,1).
Each two subsequent steps multiplies this vector by three: the two-step matrix on
these vertices has rows (1,1,0), (1,2,1), (0,1,1). After an odd extra step there
are 2·3^r walks of length 2r+1, and at even length 2r≥2 there are 4·3^(r−1).
In particular the number at length h is at least 3^floor(h/2).

For the low suffix, reading out from the units digit 0, take the first two unit
steps as 0,1,2. From 2 continue on the five-vertex path 0,1,2,3,4 with unrestricted
unit steps for l−2 more places. This gives at least 3^floor((l−2)/2) different
low words, all ending in units digit 0 in the ordinary orientation. Apply the
prescribed-ends theorem separately to every chosen physical prefix and suffix:
its proof imposed those words themselves. Different pairs have disjoint sets
of inputs because all inputs have the same length. Multiplication gives the claim.
