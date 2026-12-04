# Every fixed positive distinct semi-magic row has finitely many rational completions

Fix three distinct positive rational numbers a₁,a₂,a₃ and put
D=a₁³+a₂³+a₃³. Even if signs and repetitions are allowed in the other
six positions, there are only **finitely many rational affine 3×3 cube-root
arrays** with this exact first row, whose cubes have all six line totals D.
This is finiteness for an arbitrary fixed row in the original semi-magic
coordinates. It does not bound the first row or decide existence of a
positive globally distinct completion. The proof has no effective height
bound. The fixed-row hypothesis fixes the common scaling.

## Three column curves and a single remaining equation

Put dᵢ=D−aᵢ³>0. These three numbers are distinct. The other entries of
column i satisfy uᵢ³+vᵢ³=dᵢ. Compactify this affine Fermat curve using
its rational flex as origin. Its short model is E_d:y²=x³−432d²;
away from the boundary u=(36d+y)/(6x), v=(36d−y)/(6x). Negation on
E exchanges u,v. The single equation Σ uᵢ³=D then gives the last
row sum automatically, since Σdᵢ=2D.

We work on the affine part of the closed incidence in E_d1×E_d2×E_d3.
Each E_di has trivial rational torsion: in the exceptional class 1
a representation as the sum of two nonzero positive cubes contradicts
Fermat's theorem for exponent 3, and in class 2 the only positive pair
has equal coordinates. Each dᵢ already has the **distinct** positive pair
of the other two original row entries. See the standalone elementary
2-isogeny computation and the 2- and 3-torsion criteria in
`w14_constructive/two-gap-finiteness.md`; changing the sign of the first
Fermat coordinate identifies the sum and difference models. All rational
representatives of a common cube class have Q-isomorphic short models.

## No elliptic translate meets the affine locus nontrivially

Suppose that a translate of a Q-elliptic subgroup through a rational
affine point lies in the incidence. Every varying projection maps its
elliptic parameter isogenously to the corresponding factor, after
translation. The varying factors must therefore all have the same
rational cube class e. Indeed, over K=Q(ω) all endomorphisms of a fixed
j=0 elliptic curve are defined, and different cubic twist characters
prevent a K-isogeny. A rational that is a cube over the quadratic
extension K was already a rational cube (use the norm and coprimality of
2 and 3). Fix e>0 and write dᵢ=sᵢ³e with sᵢ>0 rational for the varying
factors. The positive, distinct dᵢ make the sᵢ distinct.

After scaling the Fermat coordinates by sᵢ, all varying projections are
[nᵢ]φ+Rᵢ for one common rational isogeny φ to E_e, signed nonzero nᵢ
and Rᵢ∈E_e(Q). This follows since End_Q(E_e)=Z and the rational Hom
group of two Q-isogenous elliptic curves has rank one. Write W=φ(T);
surjectivity lets us work with a variable W on E_e. Put f=u³ on E_e.
Then f(−W)=e−f(W). The equation on the translate is

    Σ sᵢ³ f([nᵢ]W+Rᵢ) = constant.

All poles of f lie at exactly the three-element subgroup A=ker(ρ−1),
ρ(x,y)=(ωx,y). The pole at infinity follows from ord_O(x)=−2 and
ord_O(y)=−3. At either x=0 point, y²=−432e², the numerator
36e+y is nonzero and x is a local parameter. Thus u has simple poles
at the three points and f has poles of order three there.

Group the varying terms by the class of Rᵢ/nᵢ in the uniquely divisible
group E_e(Qbar)/torsion. Their pole supports lie over the negatives of
these classes and so are disjoint between groups. The partial sum of
each group must therefore have no poles and hence be constant. Within
a group write nᵢ=g mᵢ with g>0 the gcd. Each mⱼRᵢ−mᵢRⱼ is rational
torsion and hence zero. Bézout gives R∈E_e(Q) with Rᵢ=mᵢR. Changing
variable to V=[g]W+R, the group identity has terms sᵢ³ f([mᵢ]V).
Replace each negative multiplier using f(−P)=e−f(P). The functions
f([M]V) for distinct positive M are linearly independent modulo constants.
To see this, take the largest M with nonzero coefficient. Choose any
nonzero S∈A and a point V₀ of exact order 3M with [M]V₀=S. Such a point
exists even when 3|M: in a suitable complex uniformizing lattice basis
S=e₁/3 and V₀=e₁/(3M). Multiplication is étale, so f([M]V) has a pole
there. For 0<j<M the point [j]V₀ is not in E[3] and f([j]V) is regular.
This contradicts the partial sum being constant.

Consequently each multiplier group has a signed sum of its sᵢ³ equal to
zero. There are at most three varying coordinates. One term cannot vanish;
two terms would give equal sᵢ; three nonzero signed rational cubes cannot
sum to zero by Fermat's theorem for exponent three. This excludes every
positive-dimensional Q-elliptic translate through a rational affine point.

## Mordell–Lang and a uniform cardinality form

The ambient group of rational points is finitely generated. By
Mordell–Lang, every irreducible component of the Zariski closure of the
rational affine incidence points is a translate of an abelian
subvariety. Each component has a dense rational subset off the other
components and is Q-defined. Its translation to the origin through a
rational affine point is defined over Q as well. A positive-dimensional
abelian subvariety of a product of elliptic curves contains a Q-elliptic
subvariety: take a nonzero projection to a factor and the image of its
dual, using a rational polarization to return to the abelian subvariety.
This contradicts the previous exclusion, proving finiteness.

There is also a noneffective uniform count depending only on the three
rational ranks. On the product let L be the sum of the pullbacks of the
elliptic origin divisors. The three pole divisors of fᵢ have degree 9.
Clearing the poles of the sum defines an effective divisor numerically
equivalent to 9L: generically on any one pole plane precisely one term
has a pole. Its L-degree is 9L³=54. Thus its geometric components have
positive L-degrees summing to at most 54. Apply uniform Mordell–Lang
(Theorem 1.1 of Gao, Ge and Kühne) componentwise over Qbar with Γ the
product of the three rational groups, of rank r. Each resulting coset
meets the affine rational locus in at most one point. Otherwise the
nonzero difference of two such points is nontorsion; its multiples have
positive-dimensional Q-defined Zariski closure, whose identity component
translates through an affine rational point inside the same coset,
contradicting the exclusion above. Hence a bound is 54 C^(1+r), with
C=max_{1≤j≤54} c(3,j). It is not an explicit numerical bound or an
algorithm listing all completions.

References: Faltings, Mordell–Lang for finitely generated subgroups of
abelian varieties (also Rémond, Décompte dans une conjecture de Lang,
Invent. Math. 142 (2000)); Gao, Ge, Kühne, Uniform Mordell–Lang,
Theorem 1.1, https://web.math.princeton.edu/~tg1476/articles/UML.pdf.
