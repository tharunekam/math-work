# A line obstruction for any number of equal short-grade segments

Let the complex coordinate field of a Euclidean configuration carry a conjugation-stable place above five whose residue field is F25 and on which conjugation induces Frobenius. Choose t pairs of distinct sites. In each pair the two sites have the same normalized residue digit. Different pairs have different digits. Suppose all t segments have the same nonzero physical length.

If the four physical cross distances between every two segments take at most two values, then for t≥4 **all t residue digits lie on one F5-affine line**. In particular t≤5. With a common real scaling of the short vectors, all but at most one of their leading directions are perpendicular to this line. Equivalently four noncollinear paired digits, or any six paired digits, force a pair of segments with at least three distinct lengths among their four cross distances. No diameter or multiplicity assumption is needed for this statement.

## First variation and endpoint directions

Write z_i for the midpoint in the i-th pair and u_i for its half difference. Since 2 is a unit, the residue of z_i is the digit of this pair. The squared norms u_i times conjugate(u_i) are equal and nonzero. Stability under conjugation implies all u_i have the same positive valuation g.

There is a real element of valuation g. For example take any one u and choose an integral unit a so that a u + conjugate(a u) has valuation g. The excluded residue equation would require the ratio of the Frobenius conjugate of the residue of a to that residue to take a single prescribed value; these ratios range over the six norm-one residues. Call the resulting real element λ. Set v_i to be the nonzero residue of u_i/λ. Their residue norms are all the same. A nonzero norm fiber in F25 has six elements, grouped into **three** unoriented F5 directions modulo sign. Indeed a real scalar carrying one vector of this fiber to another vector on the same line must have square one.

For two digits let d be the nonzero residue of z_i−z_j. The four squared cross lengths are the norms of z_i−z_j ±u_i ±u_j. Subtract their common zeroth-order norm and divide by λ. The terms quadratic in u_i,u_j have positive residual valuation after this division. The four residues obtained are ±p±q, where p=Tr(d conjugate(v_i)) and q=Tr(d conjugate(v_j)). These describe differences of actual real squared lengths, so distinct residues force distinct physical cross lengths. If both p and q are nonzero, the four sums produce at least three elements: their difference set is a translate and nonzero scalar multiple of {0,p,q,p+q}, which has at least three elements in characteristic five. Hence for configurations in the theorem, p or q must be zero.

Assign to each residue digit x_i the F5-affine line L_i through x_i perpendicular to v_i for the nondegenerate residue norm form. The preceding condition says that for every i≠j, either x_j belongs to L_i or x_i belongs to L_j. There are at most three slopes among these lines.

## Finite affine-plane conclusion

With four or more sites, one slope occurs at least twice. Choose two of its distinct sites A,B. The pair condition makes their parallel lines equal to a single line L containing both. Suppose some other site C lay outside L. Its pairings with A and B would then force both A and B onto the prescribed line through C. That line would be L, contradicting the location of C. Thus every site lies on L and there are at most five.

If two distinct sites on L were both assigned a different slope from L, neither could lie on the other's prescribed line. This contradicts the pair condition. Thus at most one chosen leading vector has an unoriented direction other than the normal to L.

## Consequences for rarity

In a configuration with only the physical diameter rare, if the total number of same-digit pairs is at most the number of sites, every same-digit pair is a diameter. Diameter geometry then permits a single equilateral triangle or a collection of doubled digits with disjoint diameter segments. The statement above applies in the matching case for **any** number of doubled digits. In particular a norm bank has at least three true cross lengths whenever four doubled digits are noncollinear or six digits are doubled.
