# Summing two-contact bounds over all heavily occupied lines and unit circles

Let P be any set of n planar sites. For every fixed η>0 the number of distinct three-rich unit circles which have **some pair of contacts on the same line or unit circle containing at least n^(7/16+η) sites of P** is o(n²). The circle is allowed to choose any such supporting line or circle. For threshold √n, the upper bound is O_ε(n^(15/8+ε)). No coordinate, group, or placement condition is imposed on P or the remaining contacts.

For a fixed support G with s sites the count of rich circles with two contacts on G is at most

    1 + O_ε(s n^(7/8+ε)+s^(7/6)n^(2/3)+s^(3/2)+n√s).

For a circular support the leading 1 accounts for the support itself. The other circles have a third site outside G. The estimate follows from the two correspondence proofs in two-contacts-on-one-line.md and two-contacts-on-one-unit-circle.md. The constants are uniform, as a Euclidean isometry moves every allowed support to the standard model of its type.

By the two-degrees-of-freedom point–curve incidence bound, the number of lines and unit circles with occupancy at least s is O(n²/s³+n/s) for s≥2 (enlarging the absolute constant at small s). Two sites determine just one line and at most two unit circles, and distinct supports intersect in at most two points. For each dyadic occupancy class [s,2s) above t, multiply these estimates. Absorbing a factor O(log(2n)) from the classes, the respective contributions from the four nonconstant terms are bounded by fixed multiples of

    n^(7/8+ε)(n²/t²+n),
    n^(2/3)(n²/t^(11/6)+n^(7/6)),
    n²/t^(3/2)+n^(3/2),
    n³/t^(5/2)+n²/√t.

The support count itself is at most O(n²/t³+n/t). At t=n^(7/16+η), every exponent is strictly below 2 if ε is chosen sufficiently small in terms of η. At t=√n the displayed largest exponent is 15/8+ε, after renaming ε to absorb the logarithm. For η so large that t>n the count vanishes.

## Companion points for a circle with exactly one supported site

Fix one supporting unit circle or line G containing s original sites A. If an original rich circle T meets A in exactly one site a, it also meets G at a second geometric intersection u, unless tangent there. At most two unit circles tangent to a fixed supporting line or unit circle pass through each a as a contact of tangency. Count coincident support circles separately. Designate one exterior input site z of every nontangent T. Let d_u be the number of target circles assigned to the companion u, allowing all u even when they are absent from P. The two-walk argument actually gives

    Σ_u d_u² = O_ε(s² + n² + s n^(7/4+ε)+s^(4/3)n^(4/3) + n s).

Here is the adjustment to the fixed-support proof. Use A for the two end columns x,y, use the set of all companion points for the intermediate u, and use the original n sites for the exterior labels z,z′. Every row (a,u,z) represents at most one T. Except for the centered circular-support label discussed below, each fixed (u,z) has at most two choices of a. Equal labels or equal folded labels in the line proof thus cost O(Σd_u). Distinct labels cost at most a constant per point–composite-curve incidence, even though u ranges over all companions. Hence the bound for Σd_u² is the incidence estimate at s² points and O(n²) curves plus O(Σd_u); since Σd_u≤s(n−1) by the fixed-pin bound, this gives the display. For a unit support, if the exterior label z equals its center, for each a there are at most two companions u because |a+u|=1 in centered unit coordinates. One may instead designate another exterior contact: there are two distinct exterior input sites and at most one can be the center. No such label is then used. Signs of b in the line proof can be folded, multiplying counts by at most an absolute constant.

Consequently, if at least δ s n distinct rich circles with exactly one supported site occur on G, the number of distinct second intersections is at least a constant times

    (δ s n−2s)² / (s²+n²+s n^(7/4+ε)+s^(4/3)n^(4/3)+ns)

whenever δ s n>2s. This follows by Cauchy–Schwarz. For macroscopic s comparable to n and fixed δ>0, at least Ω_(δ,ε)(n^(5/4−ε)) distinct geometric companion points are needed. They are outside the original input set in the exactly-one case. This establishes a necessary dispersion of the missing companions, without bounding their total number by n.

The original problem still allows a quadratic family in which the reuse of third input contacts coexists with widely dispersed geometric companions. The two-supported-site result does not resolve that possibility. For historical context, Mpouralntinio's site notes 996059 and 1000538 distinguish the previously informal two-contact bound from this one-contact issue.

There is a second independent restriction in the one-contact case when G is a unit circle. At each supported input site a choose up to L cosets of its own rank-r subgroup of the unit circle. In coordinates centered at the center of G, consider only T whose possibly absent companion u satisfies u/a in this union or its inverse. Then the number of such T is

    O(n + L exp(C(r+1)) n^(2/3)s + n s^(1/3)).

Add the O(s) tangent circles separately. Indeed the internal-support proof in one-pinned-chord.md uses only the unit modulus and the coset restriction on u. Its third-moment argument never requires u to belong to the input set. Assign one actual outside input head z and keep one representative per (a,z); these pairs have multiplicity at most two. The three-tail lemma gives at most Q s³+sn incoming stars with Q≤L³exp(C(r+1)), since at most s triples of supported tails allow another geometric candidate. Hölder gives the displayed estimate even when s<3√n, by retaining its sn term. The same conclusion holds with the three-pin joint rank defect in place of r by the local specialization proof. For s comparable with n, a quadratic exactly-one-contact family must therefore defeat every bounded-complexity collection of pin-specific rotations for its *missing* companions, along with the dispersion bound above. The actual second exterior contact remains a requirement when applying this inverse to the original problem.
