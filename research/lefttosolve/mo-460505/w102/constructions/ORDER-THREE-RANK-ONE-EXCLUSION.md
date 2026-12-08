# Exclusion of the (3,2,2) order-three Jordan type

**Theorem.** In a hypothetical regular ternary translation model of MO 460505 with 2187 points, three-point lines and 27-point planes, every nonidentity linear automorphism has Jordan type (3,3,1). In particular its squared nilpotent part has rank two.

This uses the fixed-host theorem at 82356e0fb8d1ed963b4b053f14c9c38febde2c4c, the order-27 exclusion at 6db4dec6ed503ebffae7c8dd7cf2bf6bde6dbdfb, and the independently replayed host-weight bound HOST-WEIGHT-26.md in constructions/host-fiber-packing. No extra symmetry assumption on the host configuration, or Bose restriction, is made.

## Proof

Let g be a nonidentity linear automorphism. The cited results give g^3=1, H=ker(g-I) a three-dimensional vector host, and the two remaining Jordan types (3,2,2) and (3,3,1). Put N=g-I. The 112 short projective directions S are a cap. If x represents a short outside H and N^2 x=0, then x,gx,g^2x have representatives x,x+Nx,x+2Nx. These are three distinct collinear projective points: Nx is nonzero and independent of x by nilpotence. This contradicts the cap. Consequently S intersect PG(ker N^2) is precisely S intersect PG(H), consisting of four points.

Suppose the Jordan type is (3,2,2). Then E=ker N^2 is a hyperplane of dimension six. H is its only contained host. Indeed every host contains four shorts, all shorts in E belong to H, and distinct hosts share at most one projective point. In particular any other host intersects E in exactly a projective line (four points).

Each projective point P has host multiplicity 1+3w(P), where w is nonnegative integral, supported on the shorts; sum_P w(P)=108. These are the multiplicities used in HOST-WEIGHT-26.md and HYPERPLANE-ROSTER-AND-QUOTIENT-CODE.md. Summing multiplicities over E in two ways gives

    364 + 3 W(H) = 13 + 108*4 = 445,

where W(H) is the sum of the four short weights in H. Thus W(H)=27. This contradicts the established bound W(H)<=26 for every host. The (3,2,2) type is excluded.

An alternative count not requiring the displayed hyperplane formula: the 360 nonshort points of E include nine in H. Each of the 108 other host intersections contains three or four nonshort points, according as it contains a short or not. If b intersections contain a short, then 351=432-b, giving b=81. Those are exactly the 3 W(H) other hosts meeting H, again yielding W(H)=27.

For the surviving (3,3,1) type the same cap argument gives a five-dimensional space E=ker N^2 whose only shorts are the four in H. Exactly W(H) other hosts meet E in a projective line: all other hosts meet it in one projective point, and counting yields 121+3W(H)=13+4b+(108-b). This additional necessary condition does not exclude the rank-two type.

The proof is a mathematical deduction from pinned prior results and integer counts, not a new Lean-kernel verdict or a root proof. No construction search interval or other worker assignment is changed.
