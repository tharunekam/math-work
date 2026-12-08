# Close the 11-site boundary of the opposite lower palette

Independent continuation of 67bf835991873d742a0fb603153cf75e7a43dee3. No foreground edits and no canonical filing. Ordinary mathematical proof, exact replay, candidate Lean lemmas.

**Theorem.** In the three-doubling-orbit, two-valuation-grade characteristic-three setting, suppose two distinct opposite residue labels are at the lower grade and the single higher orbit consists of the physical diameter. Then n<=10. More generally the two-lower/one-upper orbit ordering satisfies two rare distances (using the previous nonopposite cases and rare high-fiber budget).

By the previous diameter triangle theorem a fiber of size three permits at most five sites. By the previous trapezoid valuation theorem at most two fibers are doubled. Split and rank-one lower quotients already have n<=9. For the anisotropic F3 rank-two quotient, n<=11. If n=11, there must be exactly nine occupied residue vectors and two doubled fibers. We exclude that equality case directly, not by the pending eleven-site classification.

**Normalize the two doubled fibers.** The previous pair geometry makes their endpoints an isosceles trapezoid with equal legs in one lower doubling orbit (call it orbit 1). Normalize the physical leg length to 1; its two parallel bases have positive lengths p=2^(-a), q=2^(-b), a>b>=0 and a+b odd (swap bases if needed). In particular a-b is odd. Its height h>0 satisfies h²=1-(p-q)²/4. Write the endpoints P=(-p/2,0), Q=(p/2,0), R=(-q/2,h), S=(q/2,h), with diameter fibers {P,S} and {Q,R}. All squared distances in orbit 1 are rational powers of 4. The other lower orbit (orbit 2) has squared distances U*4^j for an initially arbitrary positive real U.

**Full residue support.** Scale the reduced anisotropic norm by the nonzero norm of the difference of the two doubled residues. Its quotient can be coordinatized by F3² with norm x²+y², and doubled residue vectors A=(0,0), B=(1,0). To see this, any anisotropic binary form over F3 is diagonal with equal nonzero diagonal coefficients (opposite coefficients would be isotropic). With v=B-A, the perpendicular vector Jv=(-v_y,v_x) has the same norm, is orthogonal and forms a basis with v since its determinant is the nonzero norm. In this basis all nine residues are occupied. A site at (0,1) has norm 1 to A and 2 to B; hence it has different lower orbit colors to the two doubled fibers. The three sites (2,0),(2,1),(2,2) have equal nonzero norms to A and B, and their mutual norms are all 1 (orbit 1, the A-B color). These three sites are singletons.

**Mixed color forces rational metric.** For every point X=(x,y), let r_P,r_Q,r_R,r_S be its four squared distances to the trapezoid anchors. The exact relation

q*r_P+p*r_S=q*r_Q+p*r_R

follows by subtracting opposite base distances (r_P-r_Q=2px and r_R-r_S=2qx). For the mixed color site, the left pair is in one orbit and right pair in the other. All coefficients p,q and powers of 4 are positive rationals. The equality expresses U as a ratio of two positive rational sums, hence U is rational. Thus all lower squared distances, and the diameter squared D=1+pq, are rational in this normalization.

**Three common-color points on the axis.** For any site whose four squared distances to P,Q,R,S are in one lower orbit, each of r_P-r_Q and r_R-r_S is either zero or that orbit's scale times a difference of two powers of 4. A nonzero difference of powers of 4 has EVEN 2-adic valuation: factor out the smaller power of 4, leaving an odd unit. The equality q*(r_P-r_Q)=p*(r_R-r_S) cannot hold with both differences nonzero since the common orbit scale cancels and the valuations of p and q differ by an ODD integer. Since p,q are nonzero, both differences vanish; therefore x=0. This applies to all three bisector sites above, independent of which of the two lower colors they use.

**Contradiction from the height squareclass.** For an axis site X=(0,y), the identity

2*y*h=r_P-r_R+h²+(q²-p²)/4

shows y*h is rational (all squared radii and h² are rational). Choose any two distinct bisector sites with heights y,z. Their physical separation squared (y-z)² belongs to orbit 1, so y-z is a nonzero rational up to sign (a power of 2). Because y*h and z*h are rational, h=(y*h-z*h)/(y-z) must be rational. But

(2^(a+1)*h)² = 2^(2a+2)-(2^(a-b)-1)² ≡ 7 (mod 8).

Here a>=1 and a-b>=1. An odd rational square of integer value cannot be 7 modulo 8: in reduced numerator/denominator both are odd (or use the elementary fact that a rational square root of an integer is integral), and odd squares are 1 modulo 8. Contradiction.

So full support with two doubled fibers is impossible. Consequently n<=10 and the existing stock five-through-ten theorem applies. This closes the last opposite-lower singleton-diameter subcase in ordinary mathematics. Together with the preceding nonopposite lower cases, and the high-fiber rare budget when the upper orbit has two physical labels or is not the diameter, every two-grade profile with two lower doubling orbits and one higher orbit now has the ordinary two-rare conclusion. The remaining independent three-orbit work is rank-one singleton lowest with opposite upper palette, and rank-one lowest with three distinct grades. None of these restricted statements is the unrestricted prize theorem.

The Lean module contains fifteen candidate exact lemmas for anchor balance, rational ratio, valuation parity, axis/height, mod-eight finite obstructions, F3 support and the final cardinality. The actual physical and valuation transfers are still ordinary arguments. Exact arithmetic replay is not a kernel receipt.
