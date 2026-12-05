# Ancestral affine-line obstruction for transverse norm towers

This result applies to every tower constructed in TransverseBoseChowlaNorm.md, including parameters with both nontrivial Frobenius eigencomponents.

Fix p≡1 modulo 3. Begin at any ancestral stage with base F₀ of size q₀ and cubic field K₀. After n further degree-p Artin–Schreier steps, write F_n for the field with q₀^(p^n) elements and K_n for its cubic extension. At each step, take the distinguished lifts of the previous logarithms. Their parameter map is the inverse of the F_p-linear permutation t↦t^p−c t on the previous base field. The lifted parameters therefore lie in F_{n−1}, even though they are then regarded as parameters of the full line over F_n.

## Increasing order of uniqueness on each ancestral prime-field line

Fix an affine prime-field line of ancestral parameters, s₀+t₀F_p, with t₀≠0. Its distinguished lifts have the form s_n+t_nF_p with s_n,t_n in F_{n−1}, t_n≠0. This follows by applying the F_p-linear inverse at every step.

Let θ_n be the cubic parameter at level n. For n≥1 define

    w_n = (θ_n+s_n)/t_n.

This element lies outside K_{n−1} because θ_n does, and outside F_n because θ_n has degree three over F_n. Both s_n and t_n lie in the intersection of those two fields. The cyclic extension K_n/F₀ has degree 3p^n. Its maximal proper intermediate fields have degrees 3p^(n−1) and p^n; these are exactly K_{n−1} and F_n. Hence w_n generates K_n over F₀ and has degree 3p^n over F₀.

The members of the lifted affine line are t_n(w_n+u), u in F_p. In a comparison of h-fold products, the common power t_n^h cancels. For h≤3p^n, equality would give a polynomial in w_n of degree at most h−1 over F₀ by subtracting two monic products of h linear factors. This polynomial must vanish identically. Unique factorization then identifies the multisets of u's. Thus the p lifted logarithms form a B_(3p^n) set modulo |K_n×|.

Any three distinct ordinary representatives a<b<c from this line have diameter c−a≥3p^n+1. If h=c−a were at most 3p^n, the equality

    (b−a)c + (c−b)a = (c−a)b

would give two distinct h-term representations, with a and c on one side and only b on the other. Padding the two representations to length 3p^n preserves their difference. The conclusion holds for any additive translation and multiplication by a unit in the cyclic exponent group.

## How many fixed ancestral coordinates can remain bounded?

A set S of ancestral parameters whose distinguished representatives remain in intervals of bounded lengths through all subsequent stages can contain no three collinear points over F_p. In particular, when q₀=p, at most two ancestral points can stabilize.

For a general q₀=p^e, fix a point of a nonempty S. The other |S|−1 points must determine different one-dimensional F_p-directions through that point. There are (q₀−1)/(p−1) directions, giving

    |S| ≤ 1 + (q₀−1)/(p−1).

A cap also has no nonconstant three-term arithmetic progression. The Ellenberg–Gijswijt bound for such subsets of F_p^e therefore supplies constants C_p and c_p<p for which |S|≤C_p c_p^e. In particular the ancestral fraction |S|/q₀ tends to zero with the ancestral dimension e at fixed p. The primary theorem is Jordan Ellenberg and Dion Gijswijt, “On large subsets of F_q^n with no three-term arithmetic progression,” Annals of Mathematics 185 (2017), 339–343, https://annals.math.princeton.edu/2017/185-1/p08.

## Consequence for a cubic integer-threading proposal

Suppose a proposed integer sequence has a_n≤D n³ for a fixed D>0. Near the natural cyclic scale M_n=|K_n×| one has at least floor((M_n/D)^(1/3)) sequence entries at most M_n. This is a positive fraction of |F_n| for large n. If at every such stage all these entries occupy different parameters of the stage template, and each remains an ordinary integer coordinate through the distinguished lifts at every later stage, the ancestral cap bound contradicts that fraction. This excludes that specified construction. A family using other lifts, late insertion of small entries, or unrelated cyclic templates need not obey the ancestral-line hypothesis.

The mixed Frobenius calculation shows why merely checking coincidences of one-step cubic Frobenius differences cannot establish this obstruction. The degree argument uses all later steps and the F_p-linearity of the actual distinguished maps.
