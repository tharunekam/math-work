# Every fixed negative power except inverse Frobenius powers is eventually excluded in even degree

Let D≥3 be odd and let q=2ᵐ. If q≥32D⁶, then on GF(q²) every positive exponent representing −D modulo q²−1 has a derivative fibre of size at least six at increment one. The bound applies to nonunits as well. It covers the wild case D≡3 modulo four and the tame case D≡1 modulo four. In the tame case the [three-lift argument](NEGATIVE-POWERS.md) gives the stronger threshold q²≥32(2D)⁶.

For any fixed positive integer L write L=2ʳD with D odd. Applying the 2ʳ-th power map to the outputs preserves differential uniformity. Hence for all sufficiently large even degrees the negative exponent −L can be four-uniform only if L is a power of two. Conversely, if D=1 the inverse power has differential uniformity four on every even-degree binary field. Indeed for input difference one its non-endpoint derivative is 1/[x(x+1)] so a fibre has at most two non-endpoint inputs. The endpoints and the two primitive cube roots all lie above one in even degree. This gives an eventual classification within the fixed negative integer exponents; the unrestricted A401119 problem involves integers varying with the degree.

## The geometric group is doubly transitive

Put h=(D+1)/2, allowing h to be even. From the [pair polynomial](NEGATIVE-POWERS.md) the reciprocal pair-centre U=1/[x(x+1)] maps to the output b by the monic degree-D polynomial P(U)=Uᴰ S_D(1/U). Its root at zero has multiplicity h. Its h−1 other roots are nonzero and simple. The geometric cover P(U)=b is connected and separable. In the Galois closure, geometric inertia at b=0 is transitive on the h roots specialising to zero and fixes the h−1 other roots individually. This local description uses the orbit sizes of inertia, equivalently the ramification indices over an algebraically closed residue field, so it also holds when h is even.

Write Ω for the D roots and G for the geometric monodromy group acting on Ω. Any proper nontrivial block system would have blocks of size s dividing the odd D, hence s≤D/3<h. A block containing both a moved member of the h-point orbit and a fixed member would be stabilized by all of inertia, since it contains a fixed point. It would contain that entire h-orbit, contradicting s<h. Thus the h-point orbit is a union of blocks, giving s|h and contradicting gcd(D,h)=1. In this primitive action the inertia group has exactly one nontrivial orbit and at least one fixed point. Jordan’s theorem gives double transitivity. [M. W. Liebeck, *Extensions of a theorem of Jordan on primitive permutation groups*, introduction](https://doi.org/10.1017/S1446788700023181).

## An odd fixed-point count in the Frobenius coset

Let A be the arithmetic monodromy over GF(q)(b), and let C be the coset of G inducing q-th powering on the field of constants of the splitting field. If F(γ) is the number of roots fixed by γ∈C, double transitivity yields the identities

    average over C of F = 1,
    average over C of F(F−1) = 1.

For either identity take the transitive G-set of individual roots or ordered distinct pairs. Fix a representative σ of C. For each point y the number of g∈G satisfying gσ(y)=y is |G| divided by the size of the corresponding set. Summing over y proves both identities. It follows that the average of F(F−2) is zero. Thus a coset containing any element with an odd number of fixed roots contains an element fixing at least three: an odd value ≥3 already suffices, and the negative contribution from a value one requires a positive contribution elsewhere.

The tame pole at infinity supplies the required odd value for every q. Embed the splitting field in the geometric Laurent-series field k((T)), with k an algebraic closure of GF(q) and Tᴰ=1/b. The polynomial TᴰP(V/T)−1 has the D distinct roots of Vᴰ=1 modulo T. Hensel’s lemma labels all its lifts by those roots of unity. The coefficientwise q-power map fixing T preserves the original splitting field, fixes GF(q)(b), and belongs to C. It acts on the labels by ζ↦ζᑫ. Thus it fixes exactly gcd(D,q−1) labels, an odd integer. No arithmetic coprimality condition is needed.

## A triple curve rational over the half-degree field

Choose a coset element γ fixing an ordered triple of distinct labels. The G-orbit of that triple is invariant under arithmetic q-Frobenius: γ fixes an element of the orbit, normalizes G and represents a generator of A/G. On the finite étale configuration of ordered distinct triples away from branch values, G-orbits index the geometric connected components. This invariant orbit therefore gives a geometrically integral component over GF(q). Let Y be its smooth projective normalization. This descent step only uses the chosen orbit, even if the whole triple configuration has other components.

Over closed constants the two-coordinate projection of Y has degree D(D−1) over the b-line by double transitivity. It is the compositum of two rational single-coordinate fields, each of extension index D−1. Castelnuovo’s inequality gives g₂≤(D−2)². Write e for the degree of the three-coordinate field over the two-coordinate field. Then 1≤e≤D−2, and its degree over the rational third-coordinate field is (D−1)e. Applying the same inequality to that compositum gives

    g(Y) ≤ e(D−2)² + (e−1)((D−1)e−1) < 2D³.

The degree over the b-line is at most D(D−1)(D−2). The separable degree-D polynomial from the rational U-line has total different degree 2D−2. Thus it has at most 2D−2 geometric branch values. Deleting those together with b=0 and infinity removes fewer than 2D⁴ geometric points of Y. For q≥32D⁶, the Weil lower bound q+1−2g(Y)√q exceeds 2D⁴. Hence Y has a GF(q)-rational point above a good finite value. Its three coordinates are distinct nonzero U∈GF(q) with common P(U). Each equation x²+x=1/U splits into two distinct roots in the quadratic extension GF(q²). Distinct centres give disjoint pairs, producing six original derivative inputs. [H. Stichtenoth, *Algebraic Function Fields and Codes*, Theorem 3.11.3, Riemann–Hurwitz, and the Hasse–Weil bound](https://doi.org/10.1007/978-3-540-76878-4).

The conclusion is an ordinary proof using finite permutation groups and curves. There is no formal claim for the remaining universal H4 target.
