# Lifted complementary-corner classification and collision spacing

Research only. New delegated construction scope while the exact root remains owned by generation 153. No aggregate checker or STATE modifications.

## Local inverse theorem (all prime powers)

Let A,B be nonempty finite sets in (Z/p^k)^2 with (x_a-x_b)(y_a-y_b)=0 modulo p^k for every cross pair. Let r,s be the minimum truncated p-valuations of the cross differences in the two coordinates. All points of A union B have a common x residue modulo p^r and a common y residue modulo p^s: the complete bipartite graph is connected, so equality of a residue propagates along edges.

If r+s >= k, this is a common rectangular congruence coset, and one may weaken the two exponents to sum exactly k.

Otherwise put h=k-r-s>0, subtract the common origins, and divide the coordinates by p^r,p^s. The normalized cross products are zero modulo p^h. Both coordinate minima are now zero. Assume each color has at least two distinct normalized residue pairs modulo p (the nondegenerate hypothesis).

Modulo p, A must contain two points differing in both coordinates. Indeed, if not, any two distinct points lie on a common row or column, and any third point sharing a coordinate with both must lie on that same row or column. Every opposite point sharing a coordinate with both must also lie on that row or column. This contradicts one of the two zero minima. For two points (a,c),(b,d) with a!=b and c!=d, the only points sharing a coordinate with both are (a,d),(b,c). Since B has two points modulo p, both occur. Applying the same argument in reverse gives exactly the two diagonal A corners modulo p.

The rectangle lifts *without any additional corner multiplicities modulo p^h*. For example, every cross pair in the two corners with first coordinate a has a unit second-coordinate difference; hence their first coordinates agree modulo p^h. Since both corners are nonempty, each of their first coordinates is fixed modulo p^h. The same applies to b and to the two second-coordinate classes. Thus A and B lie in opposite two-corner masks of a single rectangle modulo p^h, whose horizontal and vertical gaps are units. In original coordinates each corner fixes x modulo p^(k-s) and y modulo p^(k-r). Conversely every such lifted mask has all cross products divisible by p^k. No assumption of high density or a full period is needed. When one color has singleton normalized image, this theorem makes no claim beyond containment of the other image in the union of the two coordinate lines at that singleton.

## Actual integer squared norms and stronger same-corner collision congruence

Use integer Gaussian points and an odd split prime p. Let i_p be either square root of -1 in Z_p. Set X=real+i_p*imag and Y=real-i_p*imag so N=XY exactly in Z_p. Assume p^k divides every integer cross norm. Apply the classification above; the corner hypotheses concern actual point reductions. If b,b' are distinct targets in the same exceptional corner and a is any opposite pin, and N(a-b)=N(a-b'), write u=X(b-a), u'=X(b'-a), v=Y(b-a), v'=Y(b'-a). The coordinate valuations, up to interchanging X,Y, satisfy
  v_p(u)=r, v_p(u'-u)>=r+h,
  v_p(v')>=s+h.
The equality gives u(v-v')=(u'-u)v'. Taking valuations (with infinity allowed for zero) gives v_p(v-v')>=s+2h. Consequently
  v_p(N(b-b')) >= r+s+3h=k+2h.
This is stronger by p^h than the same-corner spacing from the raw rectangle alone (which gives k+h). If b,b' instead have different corner tags at this prime, their two normalized differences are both units, so v_p(N(b-b'))=r+s=k-h.

At a regular prime (r+s>=k), every target difference has norm divisible by p^k. Apply to any finite set of distinct split primes with powers p^k and assume every exceptional prime has the nondegenerate images in both colors. Define M=product p^k, E=product over exceptional p of p^h, and D(b,b')=product over exceptional primes with different tags of p^h. For any distinct targets at the same actual squared distance from one pin,
  M E^2 / D(b,b')^3 divides N(b-b').
The displayed quotient is an integer (its exponent at a differing prime is k-h>=0). A disk of radius R containing the targets therefore forces
  D(b,b')^3 >= M E^2/(4R^2).
For one tag, pairwise squared distance between equal-label targets is at least M E^2. Disjoint open disks of radius sqrt(M E^2)/2 around them give at most (1+2R/sqrt(M E^2))^2 per tag. In particular if 4R^2<M E^2, the fiber has at most one target per tag. With t exceptional primes, the exact attained palette K satisfies
  K >= |B|/[2^t (1+2R/sqrt(M E^2))^2],
and in the strict-radius case K>=|B|/2^t. The stronger pairwise inequality is a weighted separation condition on actual fibers, not an assertion that all separated codes are realized.

## Scope and review

The local argument is an elementary classification proof under the explicitly checked nondegeneracy condition. The collision step uses the exact equality of integer norms, not equality only modulo p^k. If working with modular roots rather than Z_p, lift the square root by Hensel to any precision exceeding k+2h; the same divisibility proof follows. At p=2 the split Gaussian-coordinate argument does not apply. The quotient uses differing tags only, and does not impose constraints at unselected primes. Disk packing includes boundary points by using open disks. The bound is not an unrestricted planar bound and can be weak when t grows. Neither the classification nor the spacing theorem constructs root-scale palettes. No historical novelty claim; earlier squarefree zero-palette inverse results in the packet are distinct input context, and comparison against their full proof remains necessary. An external reviewer and kernel verification of the complete theorem are still needed.

Experiment plan: actual CRT corner masks at several prime-power blocks, with complete squared-distance palettes and independent arithmetic checks of cross erasure, same-tag spacing and differing-tag divisor budget. Do not count necessary supports as actual labels. Preserve the exact fixed-positive-proportion epsilon/H requirement.
