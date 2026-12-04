# A universal taxicab seed cannot generate a varying monomial 2×3 additive strip

Take the generic two-sum relation x³+y³=z³+w³ over Q, and allow roots
that are nonzero rational constants times Laurent monomials in x,y,z,w.
The exponents can be arbitrary signed integers. No projectively
nonconstant 2×3 additive array of their cubes can have six distinct
positive entries on an open positive specialization. This is a generic
identity theorem. It does not exclude isolated rational specializations,
identities on special subcurves, or elliptic addition formulas involving
sums of monomials.

Write X=x³,Y=y³,Z=z³,W=w³ and L=X+Y−Z−W. The cubes under consideration
are constant multiples of Laurent monomials in X,Y,Z,W. The coordinatewise
cube map onto the hyperplane L=0 is dominant over the algebraic closure,
so a universal additive rectangle relation F among them belongs to the
principal ideal (L) of the Laurent polynomial ring. Suppose F is not
the zero polynomial. It has at most four terms. The Newton polytope of
a product is the Minkowski sum of the factors' Newton polytopes: for
any weight vector the highest-weight initial forms multiply without
vanishing in the integral domain, giving the equality of support
functions. The Newton polytope of L is the three-dimensional standard
simplex Δ with vertices e₁,e₂,e₃,e₄.

It follows that Newt(F)=Δ+Newt(F/L) is at least three-dimensional.
With at most four terms it is exactly three-dimensional, is a tetrahedron,
and has no other support points. All exponents therefore lie in an affine
translate of the linear span of differences of the eᵢ. The normal fan of
the sum, in this three-dimensional space, refines the normal fan of Δ.
Both fans have four maximal cones, so they are equal: every coarse
maximal cone must contain a full-dimensional fine cone, leaving no room
for a proper subdivision. Label the four vertices of Newt(F) by the
matching cones of Δ. Each edge vᵢ−vⱼ is a positive multiple of eᵢ−eⱼ.
The three edges of each triangle sum to zero, forcing their positive
multipliers to agree. All six multipliers are a single k>0. Integral
vertices imply k is an integer, and vᵢ=B+k eᵢ for one integral vector B.

After removing a common Laurent monomial, F therefore equals
c₁Xᵏ+c₂Yᵏ+c₃Zᵏ+c₄Wᵏ, with nonzero coefficients. Substituting W=X+Y−Z,
for k≥2 the coefficient of X^(k−1)Y is k c₄, nonzero in characteristic
zero. Hence k=1 and F is a scalar Laurent monomial multiple of L. This
classifies *all* nontrivial four-term Laurent identities of this form.

For a positive globally distinct rectangle whose relation vanishes
already as a Laurent polynomial, all four entries must have the same
exponent. Indeed, otherwise cancellation at each exponent requires two
oppositely signed terms with identical coefficients, giving an identical
entry, or leaves an uncancelled singleton. For a rectangle of the
nontrivial kind, its four exponents and coefficient magnitudes are a
single translated simplex with the common coefficient fixed by L.

In a 2×3 strip, take any column whose two entries have different
exponents. Each rectangle using that column is nontrivial. The ordered
difference of its two exponents uniquely identifies eᵢ−eⱼ, so it fixes
the whole translated simplex. One coefficient fixes the common scalar
magnitude; the other two exponents and their actual positive cube
coefficients are then fixed. The remaining two columns cannot supply
four different entries. If all vertical pairs have the same exponent,
all rectangles are of the trivial kind, forcing the six exponents to
coincide. The strip is then projectively constant. This proves the
statement.

Independent constructive-track review checked the Newton fan argument,
the unique oriented exponent edge and the cancellation case. In
particular the result places no restriction on the rank-eleven
construction using nonmonomial group operations.
