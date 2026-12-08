# Saturated planes force support lines: weight 100 is impossible

This strengthens POINT-PENCIL-BINARY-RANK.md at b37d17b17effec3f7f6f4b9dec26ad2108070164. All arguments are in the unrestricted three-point-line case. Let S be a binary plane-null support of size w, and t the number of planes through a line, with s=(m-1)/2 lines through a point within a plane.

## General odd-line budget

Let Q be a plane meeting S in q points and x in Q intersect S. Suppose q<=s. Then there is a line K in Q through x containing exactly one support point: the q-1 other support points can occupy at most q-1 of the s lines through x.

Put e=w-q-(t-1). Since K has odd support intersection, each of the t-1 other planes on K has an odd positive number of support points outside Q. Indeed two distinct planes containing K intersect in precisely K, and their off-K points partition the complement of K. In particular their off-Q support sets partition S minus Q. Write their sizes as 1+2h_R, h_R nonnegative integers. Then

    sum h_R = e/2.

Every full support line L through x not contained in Q belongs to a unique one of these other planes: the line K and L meet at x, are distinct, and generate a plane. The other two points of L lie outside Q (closure of Q would otherwise force all of L into Q). Different full lines through x use disjoint pairs of outside support points. In a plane R with 1+2h_R such points, at most h_R of those external full lines can occur. Summing proves

    number of full support lines through x not in Q <= e/2.        (5)

This is an exact bound even for unsaturated Q. In particular at the maximum intersection q=w-t+1, e=0, and every full support line through x lies in Q whenever q<=s.

Also any full support line L lies in at most one maximum-intersection plane: every plane through L contains an odd positive number of additional support points, and these counts partition the w-3 support points off L. There are t such planes. A plane of maximum intersection contributes w-t-2 additional points, consuming the entire available excess w-3-t over the baseline of one per plane. This uniqueness holds if w-3-t>0.

## Application at (v,m,t,p)=(2187,27,91,7651)

The previous point-pencil theorem gives w>=100, and every support point of a weight-100 support lies on an odd positive number of full support lines and on at least 24 ten-support planes. Here s=13 and the maximal allowed intersection is q=100-91+1=10<=s. By (5) every full support line through a point x belongs to every ten-support plane through x. Choose one such full line, which exists by the mod-eight congruence. It would then lie in at least 24 maximum-intersection planes. But uniqueness above permits at most one: its 91 planes partition the 97 support points off the line, and any ten-support plane has seven of them, consuming the entire excess six. Contradiction.

Consequently every nonzero binary plane-null labeling at the 2187-point parameters has weight at least 102. This requires no assumption about the ambient automorphism group or even that the binary nullspace is nontrivial. The earlier weight-100 histograms are valid arithmetic survivors of the first two point moments only; they cannot be realized by the actual incidence geometry.

No Lean acceptance, root proof, or construction interval reassignment is claimed.
