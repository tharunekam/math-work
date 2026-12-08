# Two rare distances through twenty-five sites with at most two extra residue representatives

Let S have 5 to 25 physical sites, and normalize its top difference grade at a conjugation-stable F25 place with Frobenius conjugation. Write s for the number of occupied residue digits and t=|S|−s. **If t<=2 then S has at least two rare physical distances**, with equilateral triangles allowed. The child structure and place ramification are unrestricted. In particular, for each size through 25 a counterexample in this field class would have to lose at least three sites when one representative is chosen per digit. The previously proved three-extra cases s=16 and 17 also stand. This is an ordinary theorem with finite verification.

The case t=0 is SINGLE-GRADE-ALL.md. If t=1 or 2, there are at most three pairs inside the residue digits in total. Every such deeper distance is rare. Under a one-rare hypothesis all of them must be the physical diameter D, and every cross distance is abundant. For s>=16 the required ranges follow from REPEATED-DIGIT-NINTH.md, because t=1 gives s<=24 and t=2 gives s<=23. Sizes at most ten follow from the existing unrestricted Euclidean theorem.

For the remaining cases s ranges from 9 through 15. If n=s+t, at least t pairs are internal. Every different cross distance would consume at least n+1 cross pairs, so there are at most floor((n(n−1)/2−t)/(n+1)) of them. For both t=1,2 the sequence of upper bounds for s=9,...,15 is 4,4,5,5,6,6,7. Choose one representative at each occupied digit. It must realize no more than this bound.

## The seven small representative classifications

Use the same Hensel lift and first-order row systems as SINGLE-GRADE-ALL.md, now testing only the upper bound on the number of colours. At least 8−k norm banks have a single physical hue. All four norms occur since an independent set in a norm graph has at most seven digits. Take one singleton as unit and test every choice of the other required singleton norms. Full tangent counts include all scalar multiples. A nonzero scalar acts by a permutation of slots in each bank, so witnesses may be represented projectively. Here every surviving assignment is in the ring chart and has exactly k observed codes. Thus every observed code corresponds to a unique true length, even if other sites lie in the configuration.

| Distinct representative sites s | Top hue bound k | Similarity classes | Distinguished sites tested for a mate |
|---:|---:|---:|---:|
|9|4|2|18|
|10|4|0|0|
|11|5|3|33|
|12|5|1|12|
|13|6|1|13|
|14|6|0|0|
|15|7|15|225|

For each observed chart, fix a genuine equilateral triangle, propagate adjacent triangle reflections, impose the physical parallelogram equations on all nondegenerate quadrilaterals with equal opposite side codes, and solve the determined squared-distance differences against already located anchors. All sites are uniquely forced, exactly as in SIXTEEN-CLASSIFICATION.md. Every surviving point set has integer coordinates in the unit triangular lattice, verified distinct residues, and exactly k squared distances. The table is therefore also the full similarity classification of the s-site distinct-digit sets under those separate hue bounds.

No palette slot remains for a new cross hue. If p were the mate at a distinguished site v, its distances to all the other representatives would have to belong to this known spectrum. Using any three noncollinear representatives other than v, enumerate all assignments of their three squared distances. Subtract equations to solve exactly for both axial coordinates of p, test the first quadratic equation and the necessary equal-residue condition, then recheck every other representative. REPEATED-DIGIT-NINTH.md gives the rational-coordinate and integrality proof. There is no such site for any of the 301 distinguished sites on these smaller shapes. This works even if additional repeats are present whenever the same bound on total cross hues is available.

The script is `node small-mate-classification.mjs 11`, with any size from 9 to 15. Its reference JSON contains the entire coordinate list and all anchor/length assignment counts. This extends the single-grade field result to configurations with genuine deeper pairs; formal verification of the local classification is pending.
