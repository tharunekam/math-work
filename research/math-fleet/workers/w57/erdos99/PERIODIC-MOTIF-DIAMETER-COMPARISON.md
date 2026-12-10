# Periodic-motif diameter comparison without any regular ring assumption

2026-12-10 UTC; w57 generation 3. Written mathematics, not independently reviewed or Lean-verified. This is independent of the Fourier disk estimate in PERIODIC-MOTIF-SHELL-COMPARISON.md. It removes the circular enclosure and regular-ring assumptions when all but a sublinear number of original sites have approximate periodic representatives. The lattice-polygon approach is adapted from Jeong (December 3, 2026), Proposition 2.12, with the period-covolume dependence retained. We give a direct cubic area-deficit proof below.

## 1. Cubic area deficit for an arbitrary convex polygon

Let K be a nondegenerate convex polygon of diameter at most D>0, with counterclockwise directed side lengths l_i, perimeter L<=pi*D (the planar perimeter-diameter inequality), area A, and S=sum_i l_i^3. Then

    pi*D^2/4 - A >= (11/144)*S/D.                    (1)

Proof: replace every side of length l by the parabolic arc obtained in its local tangent/outward-normal coordinates by y=x*(l-x)/D, 0<=x<=l. The signed-area increase for the directed curve is exactly integral_0^l y dx=l^3/(6D). This is a signed-area calculation via Green's line integral: the original side has outward normal to the right of its tangent; the outward arc followed by the reversed side encloses positive signed area. The length increment is at most

    integral_0^l (y')^2/2 dx=l^3/(6D^2)

by sqrt(1+t^2)<=1+t^2/2. Concatenating arcs gives a closed piecewise smooth curve of signed area A+S/(6D) and length L'<=L+S/(6D^2). It need not be simple; the signed isoperimetric inequality still applies. Indeed, parameterize by arc length, subtract the mean, apply the periodic Wirtinger inequality to each coordinate, then Cauchy-Schwarz to the signed-area line integral to obtain |signed area|<=L'^2/(4*pi). Since S<=D^2*L<=pi*D^3,

    A+S/(6D) <= (pi*D+S/(6D^2))^2/(4*pi)
              <= pi*D^2/4 + S/(12D) + S/(144D).

Rearranging gives (1). No claim that the outward arcs remain in the diameter-D region, or that the new curve is a packing competitor, is needed. This bound is used only to count original sites.

## 2. Density-aware lattice-coset count

Let L0 be a full-rank unit-separated lattice of covolume s. Let lambda be its shortest nonzero vector length, and let h=s/lambda. Choose a shortest vector u, extend it to a lattice basis (a shortest vector is primitive), and adjust the second basis vector by multiples of u so that its longitudinal component has modulus <=lambda/2. Its transverse component has modulus h. Since this adjusted basis vector has length >=lambda, we have h>=sqrt(3)*lambda/2. In particular lambda>=1 and s>=delta=sqrt(3)/2. Counting lattice points in parallel rows shows, for t>=lambda,

    N(t)=|L0 intersect B(0,t)| <= (2t/h+1)*(2t/lambda+1)
         <= C*(t^2/s+t/lambda+1),                       (2)

where C is absolute. This counts all vectors, so also bounds the primitive ones.

Let X be any finite subset of a translate of L0 having diameter <=d, with d>=4 and s<=d/4. We claim

    |X| <= pi*d^2/(4*s)
           + C1*(1+d^(2/3)*s^(-1/3)+sqrt(d*s)/lambda^(3/2)).   (3)

All constants are absolute. If X is empty or collinear, the claim follows from |X|<=d+1 and pi*d^2/(4*s)>=pi*d>=d+1. Otherwise apply Pick's theorem to its convex hull K after the affine lattice-coordinate map. Each oriented hull side is g_i*u_i, where g_i is a positive integer and u_i a primitive nonzero lattice vector. The u_i are pairwise distinct, since the extreme-vertex polygon has strictly increasing side directions cyclically. Thus

    |X| <= area(K)/s + 1 + sum_i g_i/2
         <= pi*d^2/(4*s) + 1
            + sum_i (g_i/2 - c0*|u_i|^3*g_i^3/(d*s)),         (4)

where c0=11/144 by (1). On the sides with |u_i|>=T, the sum of the positive g_i/2 terms is at most pi*d/(2T) by the perimeter bound. For any a>0, x>=0, the maximum of x/2-a*x^3 is 1/(3*sqrt(6*a)) (differentiate, or factor the cubic at its positive critical point). Hence the short-side terms are bounded by

    C2*sqrt(d*s)*sum_{0<|u|<T, u in L0}|u|^(-3/2).

Use dyadic shells 2^j*lambda<=|u|<2^(j+1)*lambda for j>=0. From (2) each shell contributes at most C3*((2^j*lambda)^(1/2)/s+(2^j*lambda)^(-1/2)/lambda+(2^j*lambda)^(-3/2)). Summing up to T yields at most C4*(sqrt(T)/s+lambda^(-3/2)); the first geometric series increases and the other two decrease. If T<=lambda the sum is empty and this bound still holds. Taking T=(d*s)^(1/3) in (4) gives (3).

## 3. Arbitrary periodic packing, arbitrary bounded-diameter subset

Let P be a one-separated periodic packing of period lattice L0 and M motif cosets. Then M/s<=1/delta by Thue's density theorem. Apply (3) to each coset's subset of any finite Y subset P of diameter <=d. There is no assumption that the convex hulls of the cosets are identical or disjoint. Each has diameter <=d, so the same bound applies to each separately. Summing gives

    |Y| <= (M/s)*pi*d^2/4
          + C5*(s+d^(2/3)*s^(2/3)+sqrt(d)*h^(3/2)),          (5)

using s^(3/2)/lambda^(3/2)=h^(3/2). In particular, the leading term is <=kappa*d^2, kappa=pi/(2*sqrt(3)). This retains density rather than multiplying the universal triangular-lattice coefficient by the motif count.

If P admits two independent periods of lengths <=H, use the lattice they generate for L0. Then s<=H^2, h<=H: at least one of the generators has nonzero transverse component relative to the shortest vector, and that component is a nonzero integer multiple of h. Therefore for H>=1 with H^2<=d/4,

    |Y| <= kappa*d^2
          + C5*(H^2+d^(2/3)*H^(4/3)+sqrt(d)*H^(3/2)).        (6)

For H<=d^(1/4) the first and third errors are bounded by a constant times d^(2/3)*H^(4/3) (divide the third by this term, obtaining H^(1/6)/d^(1/6)<=1). In particular (6) gives a sublinear error for H=o(d^(1/4)), without a disk enclosure, any smoothness of the original hull, or an exact regular ring.

## 4. True global optimality excludes approximate periodic representatives

Let A be any original n-point one-separated optimizer of diameter D. Suppose all but q original sites admit representatives in a one-separated periodic packing P within distance epsilon<=1/4, with two independent periods of lengths <=H. The representative map is injective by original unit separation, and its image has diameter <=d=D+2epsilon. Apply (6) for H<=d^(1/4) and large D, to obtain

    n <= kappa*D^2+4*kappa*D*epsilon+q
         + C6*(1+D^(2/3)*H^(4/3)).                           (7)

This needs no assumption that representatives are original sites, that any original distances are exactly lattice distances, or that A is triangle-free. Genuine global optimality and the disk construction in [Jeong, 2026, Theorem 1, eq. (8)](https://hexagonmath.org/pdf/2612.00324v1#page=13) give n>=1+kappa*D^2+gamma*D for D>400000, gamma=73/10000, by the strict competitor argument in PERIODIC-MOTIF-SHELL-COMPARISON.md. Consequently

    q+4*kappa*D*epsilon+C6*(1+D^(2/3)*H^(4/3))
      >=1+gamma*D.                                           (8)

Thus no sequence of unbounded original optimizers can simultaneously have q=o(D), epsilon=o(1), and H=o(D^(1/4)), even for changing periodic packings with an arbitrary number of motif points. A quantitative alternative retaining s,h follows directly from (5): the same contradiction holds for s=o(D^(1/2)) and h=o(D^(1/3)) without any constraint on the lengths of a particular chosen generating pair. This uses actual fixed-cardinality global optimality, not a local minimum or replacement minimizer.

For the original conjecture, an additional route is to derive these periodic approximation hypotheses from triangle-freeness and the original almost-unit matching, or obtain a global boundary exchange contradicting (8). The previous large-chart and bulk-grain estimates do not yet imply all but o(D) sites share a reference with such small periods. The conclusion is a conditional exclusion of periodic approximability, not proof of an exact unit triangle.

External inputs: Pick's theorem, periodic Wirtinger, planar perimeter-diameter bound, Thue's density theorem, and Jeong's positive disk surplus. The primitive-vector and signed-deficit method is credited to Jeong Proposition 2.12; the retained s,h dependence, parabolic signed-area proof, periodic-motif count and approximate-original-site comparison are the deductions here. No native proof claim is made.
