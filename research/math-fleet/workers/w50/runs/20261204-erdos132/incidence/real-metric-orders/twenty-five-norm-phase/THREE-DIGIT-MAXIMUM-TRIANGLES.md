# Two maximum-distance equilateral triangles on three residue digits

Let a stable F25 configuration occupy three noncollinear first residue digits A,B,C. Let M be the maximum Euclidean distance between different digits. Then every cross-distance graph is free of 4-cycles. The graph at M contains at most two triangles, and if it has two, they are vertex-disjoint. The bound of two is attained.

## No 4-cycle

For sites X₁,X₂,X₃,X₄ on any equal-edge 4-cycle, the two different intersections of equal-radius circles centered at X₁,X₃ are X₂,X₄. Their midpoint identity is X₁+X₃=X₂+X₄. A noncollinear triple of residues in a plane of characteristic five has distinct sums for different unordered pairs of residues, allowing repetition. Indeed a repeated residue would give either equality of two distinct digits or a three-term arithmetic progression; the others cancel a common term. The identity therefore identifies the two multisets of opposite residues. Some adjacent vertices of the cycle have equal residues, contradicting the unit norm of the cross distance.

## Consistent orientation

Any triangle at M uses one point of each digit, so is Euclidean equilateral. It forces the residues themselves to be equilateral. For an equilateral triangle labeled a∈A,b∈B,c∈C, the normalized ratio (c−a)/(b−a) is one of the two primitive sixth roots. Its residue is fixed by the three digits, and the two roots have distinct reductions at five: the roots of X²−X+1 are distinct modulo five. Thus the orientation of each labeled equilateral triangle agrees. Write its three complex points as p+vωʲ, j=0,1,2, for the same order of the labels, where p is its centroid, ω is the chosen primitive cube root, and |v|=R=M/√3.

For two such triangles write their rotations as v and w, centers p,q, d=|p−q|, and w/v=c+is. The two cyclic classes of three unequal-label cross distances have averages of squared lengths d²+2R²+R²c±√3R²s, using 1+ω+ω²=0. Every term is at most M²=3R². Hence d²/R²≤1−c−√3|s|. If c=1 the triangles coincide. Otherwise squaring 1−c≥√3|s| and using s²=1−c² gives c≤−1/2. If the triangles share a vertex, its label agrees and d²/R²=2(1−c); the displayed upper bound then forces c=1. Thus distinct triangles are disjoint.

For three distinct triangles their three unit frame vectors would have pairwise scalar products ≤−1/2. Expanding the nonnegative square of their sum forces all three scalar products equal to −1/2. Each pair then has d=0 from the same inequality, and their relative rotations are primitive cube roots. Their unlabeled vertex sets coincide, contradicting disjointness. Four or more are consequently impossible as well.

## Equality example

In Q(√−3) let ω be a primitive cube root, and take the two triangles (1,ω,ω²) and u(1,ω,ω²), where u=(−37+5√−3)/38. Then |u|=1 and u reduces to 1 at the inert prime 5, so each pair of corresponding vertices lies in one first residue digit. The real part of u is −37/38<−1/2. The two unlike-label cyclic cross values between different triangles are strictly less than 3 when squared, as 2+c+√3|s|<3 for this c. Thus the maximum cross distance is √3, attained precisely on the six edges of the two equilateral triangles. This example satisfies every stated residue and orientation hypothesis.

The exclusions concern the simplest short cycles in an arbitrary-size three-digit support. Longer cycles and their possible excess-edge contribution remain open.