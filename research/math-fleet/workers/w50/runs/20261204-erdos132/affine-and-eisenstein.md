# Rare distances in two classes of lattice configurations

Let A be a finite set of n distinct points in the Euclidean plane. Let R be the number of positive distances realized by at most n unordered pairs. Both results below use a geometric bound already developed in the W50 dyadic chain. In a set of red and blue planar sites, at most as many red–blue pairs as sites attain the maximum red–blue distance. [Dumitrescu and Guha, Theorem 3(i)](https://doi.org/10.7155/jgaa.00080)

## Affine integer lattices of noncommensurate shape

Suppose integer coordinates for the sites and a positive scale give squared Euclidean distances through the positive definite binary form

\[
 Q(m,n)=a m^2+bmn+cn^2.
\]

If the rational linear span of a, b and c has dimension at least two, then

\[
                    |A|\le 2^R .
\]

This holds uniformly in the coefficient sizes, point coordinates and cardinality. Rational coordinates in any such basis yield the same conclusion by clearing a common denominator. In particular, n≥5 already gives at least three rare distances. Earlier W50 work on difference sets gives the stronger asymptotic lower bound R≥n/2−o(n) for this class. The present proof gives the explicit inequality at every n and an integer model for all distance equalities.

A positive factor takes every value of Q on the integer lattice to a rational number if and only if that factor makes its three coefficients rational. Evaluate Q at (1,0), (0,1) and (1,1) for the nontrivial implication. This is the form of the noncommensurability assumption in the Lean sources.

First suppose that any two integer vectors of equal Q-value are collinear. Along each line through the origin the ratios between Q and the usual squared norm are constant. Consequently every equality of original distances implies an equality of squared lengths in the ordinary integer coordinate model. A positive definite metric preserves distinct sites. The Gaussian dyadic theorem applies to this one-way equality-preserving model.

Otherwise choose nonparallel integer vectors p and q with Q(p)=Q(q). Put u=p+q and v=p−q. Their determinant is −2 det(p,q), so they are independent. Their mixed inner product is zero. Set X=det(z,v), Y=det(u,z) for each integer vector z. Changing basis gives

\[
  \det(u,v)^2 Q(z) = Q(u)X^2+Q(v)Y^2 .
\]

The ratio Q(v)/Q(u) must be irrational. A rational ratio in this identity would give a common positive rationalizing scale det(u,v)²/Q(u) for every original form value. Since the ratio is irrational, equality of weighted squared lengths forces separate equality of the integer squares X² and Y². The ordinary integer model z↦(X,Y) therefore preserves equalities of distances. Its injectivity follows from the nonzero determinant. Apply the Gaussian dyadic theorem again.

The source modules are IrrationalAspect, AffineGramTransfer, AffineLatticeRare and AffineShapeRare. Their proof uses only the Gaussian integer-model result from the rational chain. It gives no claim about arbitrary positive rational binary forms such as the Eisenstein norm.

## Ternary splitting in the Eisenstein lattice

Write each site as an Eisenstein integer x+yω with ω²+ω+1=0, allowing an arbitrary shared similarity. The norm is x²−xy+y². Reduction modulo 1−ω has three residues, given by x+y modulo 3. At depth k group sites by their first k base-(1−ω) digits. Call k exceptional when at least one of those groups has all three next digits occupied. If there are b exceptional depths among the realized separations, then

\[
                     |A|\le 3^b 2^R .
\]

For a family in which every point lies on an equilateral triangle, put π=1−ω and take

\[
 A_m=\left\{\sum_{j=0}^{m-1}\epsilon_j\pi^j+\pi^m t\;\middle|\; \epsilon_j\in\{0,1\},\ t\in\{0,1,-\omega\}\right\}.
\]

Each binary prefix gives a translated copy of the nondegenerate equilateral triangle with vertices 0, 1 and −ω, scaled by π^m. Two distinct prefixes separate at their first differing binary digit. At depth m the three triangle vertices have all three residues. Each child there is a singleton. Therefore n=3·2^m and b=1, and the bound gives R≥m. These configurations contain 2^m disjoint equilateral triangles and so exclude any equality-preserving Gaussian-integer model with distinct sites.

Let d be the least residue of an Eisenstein integer z=x+yω. Write t=(x+y−d)/3. Dividing z−d by 1−ω has coordinates (x−d−t,t). When two digits agree, their squared separation is three times the squared separation after applying this shift. When two digits differ, the squared separation is nonzero modulo 3 because x²−xy+y² ≡ (x+y)² modulo 3. It follows inductively that the exponent of 3 in a nonzero squared separation equals the first digit position where the sites differ.

For each attained nonexceptional depth k, select the largest actual Euclidean length of that grade. Within every depth-k prefix group at most two next digits occur. They color this group red and blue. All red–blue pairs have grade k, so every realization of the selected length is a maximal red–blue pair in its group. Sum the red–blue diameter bound over the disjoint groups. The selected length is globally rare. Distinct depths select different lengths.

A site can be encoded by its actual trit at every exceptional depth and a bit at every nonexceptional attained depth. In a prefix group the bit distinguishes its two present trits. A pair of sites differs in the code at its first differing digit. The code is injective into a set of size 3^b2^g, where g is the number of attained nonexceptional depths. Since g≤R, the claimed bound follows. The argument applies equally to any integer model preserving equalities of distances injectively on sites.

The exponent b may grow with the configuration. In particular the argument presently gives an unbounded rare-distance count for families with n/3^b→∞. The unrestricted, unbounded-height triangular lattice remains open in this work. The source modules are EisensteinTernary and EisensteinRare.
