# Local fourth-moment capacity of the cubic residues

The coefficient 2/3 in the typical-site cube nonresidue theorem improves to every number below

    9/(1+∛2)³ = 0.779763149684619… .

For permitted affine images of the nonzero cubic residues (so the exceptional translated zero is counted as a failure) the coefficient improves to every number below 1. The modulus range, arbitrary independent choices of affine transformation, uniformity in a fixed cubic price, and Chernoff lower tail are those of `ResidueFailureConcentration.md`.

For a nonempty subset S of a finite abelian group define c(S) as the infimum of Σ_{χ≠1}|ρ̂(χ)|⁴ over real signed masses of total 1 supported on S. A minimizer exists by finite dimensionality, Parseval and the fixed total. If S is proper then c(S)>0. At a minimizing ρ, the function g whose nonprincipal Fourier coefficients are |ρ̂(χ)|²ρ̂(χ), and whose mean is 0, is real. For every real signed perturbation of total zero on S, the directional derivative is four times its pairing with g. Hence g is constant on S. Pairing g with ρ gives this constant c(S). Also ‖ĝ‖_{4/3}⁴=c(S)³. As in `HereditaryResidueSieve.md`, multiplying these mean-zero tests over any subset of independent axes and summing their disjoint Fourier contributions gives the full local factors 1+c(Sⱼ), including for arbitrary dependent row laws. Conversely the product of local minimizing signed masses realizes the product of the total fourth powers, so the tensorization is exact at the signed-mass level. All factors are invariant under group automorphisms and affine translations of the individual palettes.

Let p=1 mod 3 be prime, and C⊂Fₚ* its nonzero cube subgroup. Averaging a minimizing signed mass under multiplication by C preserves its total, support and convex upper bound. Thus for S=C∪{0} it suffices to minimize the family tδ₀+(1−t)U_C over all real t. For S=C the only invariant mass is U_C. For k≠0, the Fourier values of U_C are

    (−1+√p X)/(p−1),     X∈{2cos(θ+2πj/3): j=0,1,2},

with all three choices counted equally. Indeed, for a cubic character χ, 3·1_C=1+χ+χ² on Fₚ*, and the two Gauss sums are conjugate since χ(−1)=1. The absolute Gauss sum is √p: expand the square and use x=t y to sum the nonzero y additively. Each translated or dilated palette has the same value of c(S).

It follows that for S=C∪{0} the energy to minimize has the form (p−1)E(a+bX)⁴ with a+√p b=1. The normalized moments of X are 0, 2, 2cos(3θ), 6 in orders 1 through 4. Uniformly in every a,b,θ there is the sharp angular bound

    E(a+bX)⁴ ≥ c b⁴,      c=54/(1+∛2)³.

When b≠0 reduce to u=a/b. Minimizing the term 8u cos(3θ) sets it to −8|u|. This is achieved by a two-equal distribution, equivalent after reflection to X=(2,−1,−1). The minimum of ((u+2)⁴+2(u−1)⁴)/3 is at u=(∛2−2)/(1+∛2), giving c. Also E(a+bX)⁴≥a⁴. Therefore 1≤|a|+√p|b|≤(1+√p/c^(1/4))‖a+bX‖₄, giving

    c(C∪{0}) ≥ c(p−1)/(√p+c^(1/4))⁴ = c/p+O(p^(−3/2)).

The simpler constant 14/3 follows directly by completing the square in u⁴+12u²−8|u|+6, with the exact polynomial certificate in `CubicGaussianPalette.lean`. In the case S=C there is no free zero weight, giving the exact formula

    c(C) = [6p²−8p^(3/2)cos(3θ)+12p+1]/(p−1)³ = 6/p+O(p^(−3/2)).

Insert these local factors into the hereditary face expansion in `ResidueFailureConcentration.md`. The expected independent failure benchmark Σ[1−(1+c(Sₚ))^(−1/3)] is at least (c/6)log log y−O(1), and for nonzero cubes is log log y+O(1). This explains both constants when y is a fixed multiple of log n. The analytic and number-theoretic statements are paper proofs. Standard Gauss sum reference: K. Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*, <https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf>.
