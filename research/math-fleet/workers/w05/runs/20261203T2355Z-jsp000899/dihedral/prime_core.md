# General-position extensions of regular polygons of prime order

**Proposition.** Let p≥7 be prime. If a finite real planar set S contains every vertex of a regular p-gon, no three points of S are collinear, and |S|≤2p+1, then S determines at least floor(|S|/2) positive distances. All other points may be placed arbitrarily. This is a restricted result on Erdős 1082(i).

Put p=2h+1, n=h+1, ζ=exp(2πi/p), L=Q(ζ), and K=Q(ζ+ζ⁻¹). Normalize the seed to the vertices ζᵛ. Write Tⱼ=ζʲ+ζ⁻ʲ for 0≤j≤h, and aᵢ=2−Tᵢ for 1≤i≤h. The seed squared distances A={aᵢ} are distinct and sum to p. Also ΣTⱼ=1 for 0≤j≤h. Both identities follow directly by summing all pth roots of unity.

A point off the p lines through the origin and the seed vertices sees p distinct positive seed distances. Indeed every chord bisector is one of these lines, and every seed vertex lies on one. This settles S if it contains any such point since floor(|S|/2)≤p. If S contains the origin and every point lies on these lines, there can be no further point beyond the seed and origin. The center introduces the squared length 1, absent from the original A since a regular odd polygon has no central angle ±π/3. Hence assume every new point lies on a seed line and differs from the origin. At most one new point may occupy each line. Choosing the seed direction ζᵛ on a line, its new point has a signed radius r with coordinate rζᵛ, r real, r≠0,1. Its n squared distances to seed vertices are the distinct positive values

$$C_j(r)=1+r^2-rT_j,\qquad 0\leq j\leq h.$$

**One old chord match at most.** If Cⱼ(r)=aᵢ, then r satisfies a monic quadratic over K with discriminant four times

$$\Delta_{ij}=\cos^2(2\pi j/p)-1+a_i.$$

When r is outside K, it permits at most one such pair (i,j). Indeed, subtracting the equations of two different matches would give a nonzero linear equation for r over K, since distinct matches use distinct Tⱼ.

Suppose r belongs to K. The discriminant term Δᵢⱼ is a square in the totally real field K and consequently nonnegative at every real embedding. In particular, apply the automorphism ζ↦ζˢ with si≡1 modulo p. It implies

$$|\sin(2\pi sj/p)|\leq 2\sin(\pi/p).$$

For p≥7, sin(3π/p)>2sin(π/p) by the triple-angle identity. By monotonicity of sine up to π/2, the absolute least residue of 2sj can therefore only be 0, 1, or 2. Thus j≡0, ±i/2, or ±i modulo p.

For j=0 the discriminant term is aᵢ, which is not a square in K. To verify this, let η=exp(πi/p), which belongs to L since p is odd. Then (ηⁱ−η⁻ⁱ)²=−aᵢ, so a square root of aᵢ in K would imply a square root of −1 in L. Adjoining i to L gives Q(ζ₄ₚ), whose degree over L is two by the totient formula. Similarly for j≡±i/2 one has 1−cos²(2πj/p)=aᵢ/4 and hence Δᵢⱼ=3aᵢ/4. A square root here would yield √(−3) in L, whereas adjoining the third roots of unity gives Q(ζ₃ₚ) of degree two over L. The only remaining case j≡±i gives Δᵢⱼ=(1−cos(2πi/p))², with the two roots r=1 and r=Tᵢ−1. The former is an existing seed point. The latter uniquely identifies i, and then identifies j. This proves that at most one match occurs for any admissible r.

A radius with no match gives h+n=p distances immediately. Otherwise |A∪C(r)|=p−1 and C(r) has h new lengths. Thus a counterexample needs at least 2p total sites. There are at most p new points, so there must be one on each seed line. Their h new squared distances must be the same set at every radius.

**Equal new palettes force the same signed radius.** Let r,s be two radii, with unique matches Cⱼ(r)=aᵢ and Cₗ(s)=aₖ. The common new palette has ≥2 elements. Taking their difference using each of C(r), C(s) shows λ=s/r∈K. In particular both radii belong to K or both lie outside it.

If r lies outside K, one common new value, expressed as aᵢ+r(Tⱼ−Tᵤ)=aₖ+λr(Tₗ−Tᵥ), forces aᵢ=aₖ by linear independence of 1,r over K. Subtracting λ² times the quadratic for r from the quadratic for s=λr now gives λ²=1 and λTⱼ=Tₗ, since 1−aᵢ≠0. The option λ=−1 is impossible, as none of the Tⱼ equals the negative of any Tₗ. In fact roots of X²+TⱼX+1 are −ζʲ and −ζ⁻ʲ, neither a pth root. Hence s=r.

If r,s lie in K, both have the form Tᵢ−1 from above. For a matched radius the sum of the h new distances is n(1+r²)−r−aᵢ. Here aᵢ=1−r, so this is n(1+r²)−1. Equal sums give s=±r. If s=−r, then Tᵢ+Tₖ=2 at nonzero i,k modulo p. This would give an integer polynomial vanishing at ζ, with coefficient −2 at zero and nonnegative coefficients at all other exponents from 1 to p−1. Since the minimal polynomial Φₚ=1+X+⋯+Xᵖ⁻¹ has degree p−1, a vanishing polynomial of this form would have all coefficients equal. They do not. Thus s=r also in this case.

**The final complete second polygon.** All p extras now have a common signed radius r and hence determine the h within-ring distances r²A. Suppose first r is outside K. The matching quadratic gives r²=Tⱼr+aᵢ−1 with Tⱼ≠0, since p is odd. Therefore none of the r²aₖ lies in K. All belong to the h new values of C(r) if the entire set has only p−1 distances. The two sets of size h must then coincide. Summing them gives

$$p r^2=n(1+r^2)-r-a_i.$$

After substituting the same quadratic, the coefficient of r is hTⱼ+1, which must vanish because r is outside K. But Tⱼ is an algebraic integer and −1/h is a nonintegral rational number for h≥3. This is impossible.

Finally suppose r=Tᵢ−1∈K. Every squared distance is now in K. Under an automorphism sending i to h modulo p, A is permuted, Tⱼ values are permuted, and r becomes r*=−2cos(π/p)−1<−2. If r²A were contained in A∪C(r), the same inclusion would hold after this automorphism. Yet for aₕ=2+2cos(π/p)>3 the value (r*)²aₕ exceeds (1+|r*|)², since √3>1+1/|r*|. All values of C(r*) are at most (1+|r*|)² and all old chords are at most 4. This contradiction finishes the proof.
