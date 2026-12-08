# A unique diameter with a disk around its midpoint

Suppose A has n≥5 planar sites, a unique diameter pair P₊,P₋ of length D, and second-largest distance d. Let O be its midpoint and Q=A∖{P₊,P₋}. If every q∈Q satisfies |q−O|≤d/2, then A has two rare distances. In particular this proves the assertion at every size for **centrally symmetric sets with a unique diameter**: the center of symmetry must be O, and any q≠O in Q has its antipode in Q at distance 2|q−O|≤d. It also holds for arbitrary sets with a unique diameter and D≥√3 d.

Scale d to 1, put O at zero, and let P₊,P₋=(±R,0), so R=D/2>1/2. Every q=(x,y) in Q belongs to both closed unit disks around the two endpoints. In particular

    |q|²+2R|x| ≤ 1−R².                                  (1)

For the last assertion D≥√3 before scaling means R≥√3/2 afterwards. Equation (1) then already confines Q to the disk of radius 1/2.

Count the unit edges joining a point of Q to either endpoint by initially allowing one edge per site. Let J be the number of sites meeting both endpoint circles, and U the number meeting neither. The contact count is |Q|+J−U. The at most two double contacts lie on the perpendicular bisector with norm √(1−R²). Every unit edge entirely in Q is an antipodal pair at radius 1/2, by the triangle inequality and its equality case. These edges are a matching.

If J=0, charge any internal unit edge with an uncovered endpoint to one such endpoint; the matching makes the charges distinct. Each remaining internal unit edge joins two covered sites on the circle of radius 1/2. That circle meets the two endpoint unit circles in at most four sites in total; hence there are at most two remaining edges. The overall multiplicity is at most |Q|−U+U+2=n. If R>√3/2, (1) instead gives |q|<1/2 everywhere, and there are no internal unit edges, so again the multiplicity is at most |Q|+2=n. If J>0, the disk hypothesis gives √(1−R²)≤1/2, forcing R≥√3/2. This exhausts all cases except R=√3/2.

At R=√3/2 equation (1) gives |q|²≤1/4−√3|x|. The only possible sites at norm 1/2 are E₊,E₋=(0,±1/2), which are exactly the double contacts. The only potential internal unit edge joins these two points. For the unit multiplicity to exceed n, both must be present and U must be zero. In that event the multiplicity is n+1, the four core points form two equilateral triangles sharing E₊E₋, and each of the n−4 extra sites lies on exactly one of the two unit endpoint circles.

Here is the strict step that identifies the third distance. Write q=(x,y) for an extra site and z=(u,v) for any site in Q. One has x≠0, since the endpoint circles meet the y-axis only at E₊ and E₋. Also |x|≤1−R<R and |v|≤1/2 by (1). Therefore

    |q−z|² ≤ |q|²+1/4+|y| + (2|x|−2R)|u|
            ≤ |q|²+1/4+|y|.

The nearer of P₊,P₋ to q has squared distance |q|²+3/4−√3|x|. This is strictly larger than the preceding upper bound: |x|≤1−√3/2 makes 1/2−√3|x| positive, and from (1) we have

    (1/2−√3|x|)²−y² ≥ 4x² > 0.

Every extra site has exactly one endpoint distance less than 1. Its distance to every other site of Q is strictly smaller than this endpoint distance. The four core sites give only 1 and √3. It follows that the third-largest distance is precisely the largest of the n−4 smaller endpoint distances, and **all its occurrences are among those n−4 pairs**. It is positive and globally rare. A unique diameter is already rare, proving the result.

This is a finite geometric proof. The boundary case at n=4 explains the lower cutoff: there is no additional site to furnish the third distance.
