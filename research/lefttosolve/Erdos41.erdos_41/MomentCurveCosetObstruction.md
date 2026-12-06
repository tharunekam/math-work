# A strict improvement on quarter deletion

For all sufficiently large finite fields F_q of characteristic greater than three, **every subset of the cubic moment curve obtained by deleting at most (1025/4096)q points has the entire curve as its unique maximal B₃ completion in F_q³.** More precisely, for every point w outside the curve more than one in 100,000 of all original five-distinct-site witnesses w+γ(d)+γ(e)=γ(a)+γ(b)+γ(c) use only surviving parameters. This improves the [quarter-deletion estimate](MomentCurveQuarterDeletion.md). The proof below uses only asymptotic error bounds uniform in the field, the point, and the choice of deleted parameters.

Write δ=1/4096 and R for the deleted parameters, n=|R| and x=n/q. Suppose that along arbitrarily large field sizes the fraction z of original witnesses with no red position were at most 10⁻⁵. The quarter estimate gives z≥(1−x)(1−4x)+o(1), so x≥0.24999 for all sufficiently large q. Transfer the parameter set to the size-q+O(1) group H from [the trilinear mixing theorem](MomentCurveTrilinearMixing.md), overlooking O(1) positions in either count. The group product of the three positive positions is a constant. Write H additively in counting arguments.

## The red parameters form an approximate quarter coset

Color R red. There are E=q²/12+o(q²) unordered five-distinct witnesses in total. For an edge let r,s count its red positive and negative positions. The nonnegative defect

    max(0,r+s−1) − (4/9)(binom(r,2)+rs)

vanishes when r+s≤1 or (r,s)=(3,2). On the other possible pairs it is at least 1/3. The degree and rectangular pair-incidence estimates from the quarter note give its sum as at most E[(4x−1)(1−x)+z+o(1)]. This uses the upper degree 5q/12+O(√q) and the asymptotic E·9x²+o(q²) total of the two pair counts. The maximum in the defect adds one on each unhit edge. Thus, at most (9δ+3z+o(1))E edges have between two and four red positions.

For every ordered pair of red positive sites whose third positive site lies outside R, its witness, when the negative pair exists, belongs to those exceptional edges. An exceptional edge contributes at most two such ordered pairs. The trilinear mixing theorem, applied with the three indicator weights, shows there are at most (3δ+z+o(1))q² pairs of elements in R whose *group-law* third is outside R, even before testing existence of its negative pair. We may use the weaker bound 3.1δq² for q sufficiently large.

Let η=0.03 and let S consist of red positions a for which at most ηq of the red b have their third outside R. Then |R\S|≤3.1δq/η<0.0253q. The symmetric difference of a+R with the reflected translate of R specified by the group-law target has size ≤2ηq for every a∈S. Thus, for every d∈D=S−S, |R∩(d+R)|≥n−2ηq. In particular,

    |S∩(d+S)| ≥ n−2ηq−2·0.0253q > |S|/2.

For any d,d′∈D, the sets (d+S)∩S and (d′+S)∩S meet; hence d−d′∈D. The nonempty D is therefore a subgroup. It contains S−a₀ for any fixed a₀∈S, and summing |R∩(d+R)| over it gives |D|≤n²/(n−2ηq). These inequalities put |D| between 0.22q and 0.331q. Since |H|=q+O(1), D has index four. For C=a₀+D, the bounds on |S| show |C\R|<0.0254q and |R\C|<0.0253q for all sufficiently large q. The additive group in characteristic greater than three has no index-four subgroup. In the remaining cases H is a cyclic split or norm-one torus, and C is a coset of fourth powers.

## The negative mate moves the coset

For a fixed positive parameter a and negative parameter b, the other negative value is

    T_a(b)=a+(Ub+V)/(a²−ab−U).

This follows by writing the elementary symmetric coordinates of w+γ(b)−γ(a) as m=b−a, D=a²−ab−U, E=−V−Ub−aD: adding the other negative c eliminates the third coordinate exactly when c=−E/D. The two remaining positive sites then exist according to χ(F₊₋(a,b)) as in the quarter note. The map T_a is a Möbius involution for all but O(1) values of a: its matrix has trace zero and determinant Ua²+Va−U². On a generic a-row it preserves the set of four branch points of F₊₋(a,b), since replacing b by the other negative site gives the same discriminant of the remaining positive pair, with a square multiplier given by the ratio of the two denominators. Equivalently the two rational discriminants F₊₋/D² at b and at T_a(b) are equal identically. This is a rational identity, obtainable over the algebraic closure before restricting to simple witnesses.

Compactify the torus in the parameter coordinate b, and denote its two boundary points by r,s, allowing them to be conjugate over F_q. For U=0 these are 0,∞; otherwise they are the distinct roots of Uz²+Vz−U². For all but O(1) a the following three sets of branch points in the geometric b-line are pairwise disjoint:

* the two points r,s;
* their inverse images under T_a;
* the four roots of F₊₋(a,b).

Indeed for any fixed finite b₀,b₁ the condition T_a(b₀)=b₁ is a nonzero cubic in a with leading coefficient one. When U=0, T_a(∞)=a generically and T_a(0)=a+V/a², so the same finiteness holds for boundary coincidences involving ∞. The mixed quartic has no identically vanishing constant column in these cases: its exceptional column condition b₀²+4U=V+Ub₀=0 would force V²+4U³=0 (or V=0 if U=0), excluded in the torus cases. Its generic leading coefficient in b is a². This shows the first and third sets disjoint off O(1) a, and T_a-invariance handles the second and third sets.

Each of the conditions b∈C and T_a(b)∈C is imposed by a fourth-power covering of the projective line, branched at the first or second pair. One uses a fixed rational representative c of the coset and solves t⁴=c⁻¹φ(b) in the algebraic torus itself; the same holds with T_a(b) substituted. The square-discriminant test is imposed by a double cover branched at the third set. Every product of these three covers is geometrically connected. Over the algebraic closure the fourth powers are ordinary Kummer covers with a simple zero and pole, and the quadratic function has a simple zero. These ramification loci are disjoint: any intersection of the function field of one cyclic cover with the compositum of the others is unramified at its totally ramified place, so is trivial. Each product has bounded genus by the tame Riemann–Hurwitz formula, since its degree is at most 32 and there are at most eight branch places. All cover equations and their coset twists are defined over F_q, including on a nonsplit torus. Over a rational b away from ramification, a solvable fourth-power equation has exactly four rational solutions since |H| is divisible by four, and a solvable square equation has exactly two. Applying Hasse–Weil to the smooth projective normalizations, then subtracting the count with both coset conditions from the count with just the first, gives for each generic a

    #{b∈C : T_a(b)∉C, χ(F₊₋(a,b))=1} = (1/8−1/32)q+O(√q).

The constants are uniform. [Hasse–Weil for smooth curves over finite fields](https://www.mathe2.uni-bayreuth.de/stoll/teaching/ArithHypKurven-SS2019/Skript-ArithHypCurves-pub-screen.pdf)

Summing over a∈C, the number of mixed pairs with a,b∈C and their negative mate outside C is 3q²/128+o(q²). The O(q) exceptional pairs in the mixed-site predicate may be removed. To retain these incidences after replacing C by R, discard the pairs with a or b in C\R and the pairs with negative mate in R\C. A prescribed first or second site costs at most |C| choices of the other site. A prescribed negative mate costs at most |C| choices of a, since each generic T_a is a permutation. Thus the loss is at most |C|[2|C\R|+|R\C|]+O(q), less than 0.0191q². More than 0.004q² genuine mixed pairs consequently have a,b∈R and T_a(b) outside R. Each such witness has at least two red sites and at least one nonred site, and each edge affords at most six ordered positive-negative choices. But 6(9δ+3z+o(1))E<0.0012q², contradicting this bound. Since the entire original curve is B₃ by Newton's identities, the stated unique completion follows. Greedily selecting surviving five-site witnesses gives at least (1−o(1))q/2,500,000 vertex-disjoint witnesses per outsider: one selected edge destroys at most five times the maximum vertex degree 5q/12+O(√q).

The [exact finite-field regression](moment_curve_group_incidence.js) checks 929,162 group-law triples and 935,448 mixed mate/discriminant identities on 59 chart/field choices, including nonsplit and split tori. The [machine receipt](receipts/moment-curve-group-incidence.json) gives the simple coset-exit counts for each of the four cosets in every case.
