# Finitely many projective semi-magic squares for three specified pair-sum classes

Fix three nonzero rational cube classes for a³+b³, b³+c³ and c³+a³ in
an ordered positive row of three distinct roots. There are only finitely
many such rows (a,b,c) up to common rational scaling. Consequently only
finitely many projective positive globally distinct semi-magic cube
squares have those three prescribed pair-sum classes in an original row.
The common line total and the three individual roots are free. This is
about sums of pairs in an original semi-magic row, not differences along
an additive axis.

Choose positive representatives e₁,e₂,e₃. Each edge of the cyclic triple
(a,b), (b,c), (c,a) normalizes uniquely by a positive rational scale to
u³+v³=eᵢ. These are rational points on the respective Mordell curves
Eᵢ:y²=x³−432eᵢ². The ratio function is
G(P)=u/v=(36e+y)/(36e−y). The edge ratios multiply to one, and conversely
these three ratios uniquely recover the projective positive row. A
rational point in the positive nondegenerate incidence with product one
also reconstructs a row: take ratios successively, and each edge vector
is rationally proportional to the original normalized pair.

In the product E₁×E₂×E₃ consider the closure of G₁G₂G₃=1 away from
zeros and poles. The positive distinct pairs ensure each rational group
is torsion-free as in fixed-row-finiteness.md. If a Q-defined elliptic
translate lies in the incidence through such a rational point, the
varying projections have one common cube class e. Under the positive
rational scalings of the Mordell curves, G is unchanged, so all varying
coordinates on that factor have form G([nᵢ]W+Rᵢ). The same reduction by a
common map W, center partition Rᵢ/nᵢ modulo torsion, and Bézout argument
as in fixed-row-finiteness.md applies to orders of zeros and poles of a
product.

More explicitly, the zeros and poles of G are opposite nonzero cosets
of A=ker(ρ−1) in E[3], three simple points apiece. At y=±36e their
abscissas satisfy x³=1728e², they are 3-torsion by the division
polynomial and they form one orbit of ρ. The two orbits are disjoint
because e≠0. Also G(−P)=G(P)⁻¹. For a common center one thus reduces
to signed integer powers of G([M]V), M>0. For maximal M with nonzero
multiplicity choose V₀ of exact order 3M above a nonzero 3-torsion zero
of G. No smaller multiplier reaches E[3]. Its divisor cannot cancel,
so the product could not have been constant. Distinct centers cannot
cancel because their entire divisor supports are disjoint. Therefore
all variable signed multiplicities must cancel in pairs. Three variable
coordinates cannot do this; a single variable cannot either. With two
variables the two opposite maps multiply to exactly one, not just a
nonzero constant. The remaining ratio must then equal one. This repeats
two of a,b,c and contradicts the positive distinct row we started with.

Mordell–Lang applied to the closure of these rational incidence points
now gives finiteness, by the rational elliptic subtranslate argument
in fixed-row-finiteness.md. After fixing a representative of any one of
the finitely many projective rows, that theorem gives finitely many signed
rational affine completions; simultaneous rational scaling recovers the
projective conclusion. The result imposes no effective bound on either the
three classes or the root heights.

For a uniform cardinality version, the ratio map has degree three and
the incidence divisor has multidegree (3,3,3), hence degree at most 18
in the product polarization. Count components separately as before.
With r the sum of the three rational elliptic ranks and
C_j=max_{1≤k≤j} c(3,k) from uniform Mordell–Lang, at most
18 C_18^(1+r) positive projective rows can occur. The three column
curve classes of each such row are these same three classes, so their
rank sum remains r. Combining with the fixed-row bound gives at most
972 (C_18 C_54)^(1+r) ordered projective completions in this class family.
The constants are not explicit.

Independent review (constructive track): the ratio is invariant under
the needed scalings; the primitive point of exact order 3M works also
for 3|M; cancellation in the two-variable case gives the constant 1
exactly, not an undetermined multiplicative scalar. The incidence need
not be geometrically irreducible for the summed degree bound. These are
ordinary algebraic results; no full solution or Lean finiteness proof
is asserted.
