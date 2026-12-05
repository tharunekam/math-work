# Exact eventual differential uniformity of every fixed negative integer power

Fix an odd a≥3 and define x^(−a) at zero as zero. Put q=2^m and E_m(a)=2+deg gcd(X^a+(X+1)^a+X^a(X+1)^a, X^q−X) in F₂[X]. This is the exact endpoint-output derivative fibre at one, including 0 and 1. The formulas below give the actual maximum for every sufficiently large m. Multiplying a by a power of two leaves differential uniformity unchanged.

* If a=2^r−1, the W104 Mersenne full-splitting result gives 2^(r+1) when r+1 divides m, and 2^(r+1)−2 otherwise. Its linearized monodromy is treated separately.
* If a≡1 mod 4, use EXACT-ODD-AND-EVEN.md at eda444194c1f4fe30a76b5fd7bf0ce42f07c2564. The answer is max(E_m(a),B_m), with B_m=2a except when both the critical-sign cancellation test and the negative arithmetic sign hold, in which case B_m=2a−4.
* If a≡3 mod 4 and a is not Mersenne, the answer is max(E_m(a),B_m), where B_m=2a−4 if a≡3 mod 8 and m is odd, and B_m=2a in every other case. No finite sign test is needed in this arm.

In particular every fixed odd a≥3 has differential uniformity at least six in **every** sufficiently large binary field, including both degree parities. For a=1 the inverse has differential uniformity 2 for odd m and 4 for even m. This last statement follows by solving x²+x=1/y for nonendpoint inputs and adding 0,1 at y=1. On a quadratic tower any exponent whose restriction to GF(q) is Frobenius-equivalent to −a inherits the lower bound, without coprimality conditions on its coefficient presentation.

The remaining sections prove the third case and give a directly executable independent sign calculation for all odd a. For the first case, Blondeau–Canteaut–Charpin, DOI 10.1109/TIT.2011.2169129, establish the restricted-spectrum symmetry and the case r=2. The W104 regular rank-r splitting calculation supplies the all-r maximal fibres.

## The half-size wild tag cluster

Write a=2h−1, with h=s c, s a power of two, s≥2 and c≥3 odd. Let P_i(X²+X)=X^i+(X+1)^i and put V=1/(x²+x). The folded map F(V)=V^a P_a(1/V) is monic of odd degree a. Its unique multiple zero V=0 has multiplicity h and its h−1 other zeros are simple. The simple zeros arise from reciprocal pairs of distinct nonunity a-th roots. The folded geometric inertia at output zero fixes these h−1 simple tags and acts transitively on its h-tag support. At infinity it contains an a-cycle by total tame ramification. A block of imprimitivity meeting the support and the fixed complement is invariant under the full inertia group because it contains a fixed point. It therefore contains the entire h-set, exceeding a/2. A proper block system would thus partition the h-set into full blocks, with block size dividing both a and h, which are coprime. Hence folded geometric monodromy G is primitive.

Jones's regular-cycle classification (Theorem 1.2(1) of “Primitive permutation groups containing a cycle”, arXiv:1209.5169, also Jones–Zvonkin's explicit regular-cycle Theorem 1.2) leaves A_a/S_a, prime-degree subgroups of AGL₁(a), the natural point or hyperplane actions of projective semilinear groups of degree N_d(Q)=1+Q+⋯+Q^(d−1), and exceptional degree 11 or 23 actions of L₂(11), M₁₁ and M₂₃. The affine alternative cannot have a nonidentity element fixing h−1≥2 points.

In the projective case Q=2 gives a Mersenne number. If Q≥4 is even then N_d(Q)≡1 mod 4. If Q is odd, d must be odd, and Q≡3 mod 4 would give N_d(Q)≡1 mod 4. Thus Q≡1 mod 4, Q≥5 and d≥3. A nonidentity projective semilinear element fixes strictly fewer than (N_d(Q)−1)/2 points. Indeed, fixed points that do not span lie in one hyperplane. If they span, choose d projectively fixed independent axes. A linear nonscalar diagonal map has at most N_(d−1)(Q)+1 eigenpoints, by grouping into eigenspaces. For a nontrivial field automorphism σ, normalize each point by its first nonzero coordinate. Each later coordinate satisfies z^σ=αz with at most |Fix(σ)|≤√Q solutions. Summing the chart bounds gives at most N_d(√Q). Both bounds are strictly smaller than (N_d(Q)−1)/2 for the indicated d,Q, as follows by termwise comparison of geometric sums. The dual argument applies to hyperplanes. Inertia at zero violates this bound.

In degree 11, the involutions of L₂(11) on the cosets of A₅ and of M₁₁ on eleven points fix three points. For L₂(11), the involution class has centralizer order 12, and A₅ has fifteen involutions, giving 12·15/60=3 fixed cosets. In degree 23 the M₂₃ involution fixes seven. The Mathieu counts are recorded in the ATLAS natural permutation characters. The even index h forces the folded inertia to contain an involution, which fixes at least h−1=5 or 11 points. These exceptions are therefore impossible.

Thus G contains A_a.

Classification references:
https://arxiv.org/abs/1209.5169
https://www.labri.u-bordeaux.fr/perso/zvonkin/Research/jones-zv.pdf
https://brauer.maths.qmul.ac.uk/Atlas/v3/permrep/M11G1-p11B0
https://brauer.maths.qmul.ac.uk/Atlas/v3/permrep/M23G1-p23B0
https://brauer.maths.qmul.ac.uk/Atlas/v3/permrep/L211G1-p11aB0

## All geometric inertia is even

For a separable local degree-e field extension with inertia transitive on its e conjugates, write δ for its different exponent and take the inertia group in its local normal closure, acting faithfully on the e sheets. The Swan conductor of the permutation representation is δ−(e−1), by the conductor–discriminant formula. It is the integral, in upper numbering, of e minus the number of orbits of the positive ramification subgroup. Any nontrivial such subgroup is normal in transitive inertia, so all its orbits have the same size, at least two. If t is the largest upper break, then

    t ≤ 2(δ−e+1)/e.

Consequently when this bound is less than one there is no ramified quadratic subextension of the local normal closure, since an Artin–Schreier quadratic over an algebraically closed residue field has a positive integer upper jump. In particular the sign character is trivial there. The sign of an action on disjoint local clusters is the product of their signs, so each cluster can be treated separately even if the local normal closures intersect.

At zero use F'(V)=V^(2h−2) P_h(1/V)^2, obtained by differentiating the unfolded negative-power map. Since P_h=P_c^s has degree s(c−1)/2, the order of F' at zero is δ=h+s−2. Thus the unique ramified cluster has t≤2(s−1)/h<1 because c≥3.

The finite nonzero critical points have x=1/(1+λ) for λ∈μ_c other than one, with reciprocal pairs giving the same tag. At each of them the x-coordinate is étale over the tag line. Since −a=1−2sc, in (x+u)^(−a)+(x+1+u)^(−a) the linear coefficient vanishes at such x and the next possible exponents are 2s and 2s+1. The coefficient of 2s+1 is nonzero: its binomial parity is odd because c is odd, and cancellation would require λ^(−a−2s−1)=1, whereas gcd(c,2s)=1. Therefore either the local index is tame odd 2s+1, or it is 2s with different δ=2s. In the latter case t≤1/s<1. Infinity is tame of odd degree a. The geometric sign is consequently unramified everywhere on the projective line and trivial. This proves the exact equality G=A_a.

At the tame infinity place a Frobenius lift acts on the a-th root-of-unity labels by z↦2z on Z/a. Its sign is (2/a), or directly the parity of the inversions in the list of increasing even residues followed by the increasing odd residues. For a≡3 mod 4 it is negative precisely at a≡3 mod 8. This determines the exact constant quotient.

## The doubled input cover

The input lifts satisfy x_i²+x_i=1/V_i. The sum of all 1/V_i is zero by F'(0)=0, so the flip kernel W is contained in the even-parity space of F₂^a. The sum of any fixed choices for the x_i belongs to F₂, so every arithmetic permutation of the input sheets also has even total flips.

The geometric group on the 2a physical input sheets is transitive, since it is the monodromy of the rational map x↦x^(−a)+(x+1)^(−a). If W were zero it would be isomorphic to A_a. Its stabilizer of a tag would have to act transitively on the two physical lifts of that tag, giving an index-two subgroup of A_(a−1). This is impossible here (a≥11). Thus W is nonzero. Since a is odd no nonzero constant binary vector has even parity. For any nonconstant vector choose a triple of positions with two equal bits and one different bit. Subtracting its three-cycle translate gives a weight-two vector. Two-transitivity of A_a gives all weight-two vectors, which span the full even-parity space. This proves W is precisely that space, and that the inputs add no new constants.

A Frobenius coset of even tag sign can therefore fix all 2a physical generic sheets. A negative coset contains a transposition on tags and its flips can be corrected on the a−2 fixed tags by making the parity adjustment at a moved tag. No odd permutation fixes more than a−2 tags. Frobenius twists of the geometric splitting curve and Hasse–Weil realize both specified configurations for every sufficiently large m in the relevant residue class. A ramified fibre with a−1 distinct tags would have precisely one quadratic collision and a geometric transposition, impossible in A_a. Thus all ramified nonendpoint fibres obey the same upper bound. Only y=1 adds the two endpoint inputs; multiplying out its equation gives exactly E_m(a) as above.

An explicit sufficient generic cutoff for any non-Mersenne odd a is q≥(2a+1)^(4a). The geometric Galois curve is represented birationally by the ordered a distinct physical tags with one input lift for each, satisfying the a degree-(2a+1) equations (x_i²+x_i)^a y=x_i^a+(x_i+1)^a, subject to distinct pairs and a chosen component. Since this polynomial in each coordinate is never identically zero on a finite y-fibre, every component dominating the line is a curve. Bézout bounds its degree by Δ=(2a+1)^a. Its normalized genus is at most (Δ−1)(Δ−2)/2. There are at most 4a+1 values to delete, including the branch values, infinity and y=1, by Riemann–Hurwitz on the original separable degree-2a rational map. Each fibre of a Galois component has at most M=2^(a−1)a! geometric points. At sqrt(q)≥Δ² the Hasse margin is at least (3Δ−2)Δ²+1>(4a+1)M. This also bounds every Frobenius twist, which has the same geometric genus.

## Independent sign computation

For any monic folded polynomial f=F(V)+Y with generic roots r_i, let β=Σ_(i<j) r_i/(r_i+r_j). An adjacent swap adds one, so β realizes the sign character. Its Artin–Schreier class is B=β²+β=Σ r_i r_j/(r_i+r_j)². The checked program computes B using integer polynomials. Write a monic integer lift as E(V²)+V O(V²) and let D=Res(E,O). The squared product of the pairwise root sums equals D², as follows by taking the resultant of f(V) with f(−V) and removing the products of the roots. The ordinary discriminant is the corresponding product of squared differences. Expanding their difference modulo four gives B=N/D² after reduction modulo two, with N=(D²−disc(f))/4. To detect a geometrically trivial class, solve N=A²+AD+cD² over F₂[Y] with c∈{0,1}. This suffices because a spatially constant Artin–Schreier character over F₂ has one of these two constants; equivalently shift a geometric rational solution by a constant so Frobenius fixes it. The possible denominator divides D, and the infinity valuation bounds the numerator degree. The script solves the resulting binary linear system exactly. Its table through a=65 agrees with the proven wild sign formula and the earlier tame test.

This is a differential-uniformity result for prescribed fixed negative powers. It supplies families of exclusions within the A401119 census without asserting a value for its unrestricted root conjecture.
