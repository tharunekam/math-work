# Equality in the four-color template bound

Label the four colors in decreasing order of weight, a≥b≥c≥d. For d>0, equality in the 5/9 density bound occurs precisely when a=b=c+d=1/3 and the template is the inverse image of the balanced cyclic three-part construction under the merger of the two smallest colors. The two cyclic orientations give masks 2033 and 14398 in the sixteen-word dictionary. The homogeneous equality cone in each case has rays (1,1,1,0) and (2,2,1,1). Every proper subtemplate of either model loses a positive monomial when all four weights are positive.

For d=0 the only possible equality weights, after normalization, are (1/3,1/3,1/3,0). A model then attains equality exactly when its restriction to the three positive colors is the cyclic construction. Words involving the zero-weight color do not affect the score.

To recover the equality loci from the previously checked nonnegative cubic, examine the support of the new coordinates on each terminal cone. If a coordinate is positive, the coefficient on its pure cube must vanish. A support face contributes equality exactly when every cubic coefficient using three generators from that face is zero. The procedure enumerates all such maximal faces with integer comparisons. Of the 1,218 containing models, 68 attain equality only on the three-color boundary and two extend to positive four-color weights. The output lists the exact rays for each. No literature-priority claim is made.

Run `python four_equality.py certificate.json.gz equalities4.gz` with `emit_lean.py` beside it.
