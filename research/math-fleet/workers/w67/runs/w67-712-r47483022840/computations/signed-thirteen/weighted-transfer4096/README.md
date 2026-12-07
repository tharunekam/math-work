# A rational tail after the order-thirteen signed bound

This transfer assumes F13≤160 for all admissible templates, where F is the number of ordinary triples minus the number of holes. In a family on n≥14 points, each signed triple occurs in n−3 vertex deletions. Thus B13=160 and Bn=floor(n B(n−1)/(n−3)) give uniform integer upper bounds. At n=4096 the result is B=6,286,238,456, with C(4096,3)=11,444,858,880. For all n≥4096, averaging the signed score over every 4096-subset bounds the normalized score by ρ=785,779,807/1,430,607,360. The gap below 5/9 is 27,006,179/4,291,822,080. Finite deletion counting is valid for signed triples as every triple keeps its status upon restriction.

For probability weights x_i on finitely many colors, put O=Σ_{ordinary {i,j,k}}x_i x_j x_k, R=Σ_{i→j}x_i²x_j and P=Σ_i x_i(Σ_{i→j}x_j)². The usual weighted ordinary blowup density is D=6O+3R. Sampling 4096 independent colors and forming the admissible cloned template has expected normalized signed score 12O+6R+3P−1 = 2D+3P−1. Applying the finite estimate to each sample gives (4O+2R+P)≤(1+ρ)/3=2,216,387,167/4,291,822,080. The same follows by rational blowups and continuity. The earlier SignedPrecision bound had signed limit 5/9, hence weighted leading coefficient 14/27. The improvement in the weighted coefficient is one third of the signed gap.

For integral color masses with total M≥4096, set O,R,P to the homogeneous degree-three sums without normalization. The FiniteSignedGap exact identity, the normalized signed bound and 2 arcPairs+M≤M² imply

  4,291,822,080(4O+2R+P) + 211,428,381 M² + 2,004,958,786 M ≤ 2,216,387,167 M³.

Here the original finite-gap identity is 54S=108O+54R+27P−9M³+27M²−81 arcPairs−18M. The new normalized premise is 8,583,644,160 S≤785,779,807(M³−3M²+2M). Substitution and clearing denominators give the displayed inequality. For a rational mass vector of smaller denominator one can apply it to any common multiple ≥4096.

An ordinary tetrahedron-free 3-graph can be represented with no arcs, in which case P=R=0 and the estimate gives D≤(1+ρ)/2, approximately 0.774632. Concluding the ordinary 5/9 conjecture would require further information on the fork mass. Sufficient at a given weighted template is P≥(ρ−1/9)/3; the deletion argument does not establish such a lower bound.
