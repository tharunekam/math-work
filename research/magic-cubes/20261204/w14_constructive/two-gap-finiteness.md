# Finitely many positive strips with any two prescribed parallel gap classes

Fix any two nonzero rational cube classes A and B, allowing A=B. Up to common scaling, there are only finitely many rational additive 2×3 cube-root strips with six distinct positive roots and with those classes for two prescribed differences between columns. There are consequently only finitely many positive projective 3×3 grids having those classes in two prescribed parallel directions along one axis. The third gap along that axis and all gaps in the other axis remain free. This is an ineffective statement and leaves infinitely many choices of A,B.

Choose fixed rational representatives (the same representative when the classes agree). On E_D:y²=x³−432D² write

    L_D(P)=(y−36D)/(6x),      U_D(P)=(y+36D)/(6x).

Then U_D³−L_D³=D, and each nondegenerate rational pair determines its point uniquely. Choose the shared column of the two prescribed gaps as the first column. Normalize its gap to the second column by a common rational cube scaling, giving a scale with gap A. The gap to the third column is then t³B for some nonzero rational t. Up to this scaling the two rows have the form

    (L_A(P_i), U_A(P_i), t U_B(Q_i)),      L_A(P_i)=t L_B(Q_i),    i=1,2.

Orientations are harmless: the normalizing root scale can be negative, and t can have either sign. The actual input is positive and nonrepeating. Away from poles and zeros, the single equation

    L_A(P₁) L_B(Q₂) = L_A(P₂) L_B(Q₁)

recovers t uniquely. Its projective homogenization cuts out a closed subvariety of E_A²×E_B².

## Torsion over Q and the exceptional class 2

For any rational D≠0 the group E_D(Q)_tors has order dividing 6. At every good prime p≡2 modulo 3, cubing is bijective and the group has order p+1. For each prime ℓ≥5 choose a good prime p≡1 modulo ℓ and p≡2 modulo 3, which is possible by Dirichlet's theorem and the Chinese remainder theorem. Good reduction injects the ℓ-primary torsion, so that torsion is trivial. Good primes p≡29 modulo 36 give exactly one factor each of 2 and 3 in p+1.

Rational 2-torsion forces x³=432D², hence [D]=[2]. Rational 3-torsion would require x=0 (negative ordinate square) or x³=1728D² by the 3-division polynomial, hence [D]=1. In class 1 a nonzero difference of two positive rational cubes cannot be a rational cube by Fermat's theorem for exponent 3.

For class 2, E₂ is isomorphic over Q to y²=x³−27 and then, after shifting x by 3, to

    y²=X³+9X²+27X.

Its rational 2-isogenous curve has equation y²=X³−18X²−27X. Recall the elementary rational 2-isogeny descent: on y²=X³+aX²+bX the image of the abscissa-class map, with value [b] at (0,0), consists of square classes of squarefree divisors d₁ of b for which N²=d₁ U⁴+a U²V²+(b/d₁)V⁴ is soluble primitively (together with the identity). The product of the two image sizes is 2^(rank+2). For the first curve, X≥0 and precisely 1,3 occur using the identity and the rational 2-torsion point. For the second curve the classes can only be ±1,±3, and 1,−3 already occur. The class −1 would require

    N²=−U⁴−18U²V²+27V⁴.

Modulo 3 this forces 3|U. Then 3∤V and the right side has order exactly 3 at 3, impossible for a square. As −3 is present, excluding −1 also excludes 3. The product of image sizes is four, so the rank is zero. The only finite rational point on the original E₂ is its 2-torsion point, (12,0), giving the signed pair −1,1. It yields no positive column gap. Thus every D that occurs among roots of a positive strip has E_D(Q)_tors=0.

## Distinct classes

As proved in fixed-classes-finite.md, E_A and E_B are Q-isogenous exactly if A=B: over Q(ω) the two curves differ by a cubic character and all endomorphisms of the common CM curve are already defined. Suppose there were a Q-defined elliptic translate through a rational point in this nondegenerate strip locus. When A≠B, at least one pair of projections must be constant, since a nonconstant map of one elliptic curve to another gives an isogeny after translation. Suppose the constant pair is P₁,P₂. The ratio k=L_A(P₁)/L_A(P₂) has k³≠1 by distinctness of the two first-column entries. If either remaining projection varies, setting z=L_B(Q₂) shows that the function field contains cube roots of both z³+B and k³z³+B. Their zeros form two disjoint triples. The independent cubic radicals give a degree-nine cover of the z-line with six branch points of index three. Its genus is ten, excluding an elliptic parameter. The opposite constant pair is identical after exchanging the roles of A and B.

## Equal classes

Write E=E_D and L=L_D. Over the algebraic closure the divisor of L has simple poles at the subgroup A₀=ker(ρ−1), ρ(x,y)=(ωx,y), consisting of O and the two points of abscissa zero. Its simple zeros are the three 3-torsion points of ordinate 36D, a coset Z=S+A₀. Indeed x³=1728D² there, and the 3-division polynomial vanishes. The ρ-orbit of any one consists of all three. On E[3], the image of ρ−1 equals A₀ because (ρ−1)²=−3ρ and |A₀|=3. Thus this orbit is precisely Z. Its opposite −Z is the other nonzero coset of E[3]/A₀, disjoint from Z and A₀.

For a Q-elliptic translate through a rational point, each nonconstant coordinate has the form [n]φ+R where the same rational isogeny φ (from the parameter elliptic curve to E) is used for all coordinates, n is a signed nonzero integer and R∈E(Q). In fact Hom_Q of the two elliptic curves is free of rank one, since End_Q(E)=Z and they are isogenous. The translate is parametrized by its elliptic subgroup plus the chosen rational point. The isogeny φ is surjective, so any multiplicative identity of these functions holds as an identity in the parameter W on E.

Here the distinct functions L([n]W+R) are multiplicatively independent modulo nonzero constants, after identifying identical pairs (n,R). To prove it, pass to the torsion-free divisible group E(Qbar)/torsion. All divisors of an individual function are supported above the single class −R/n because its zeros and poles come from E[3]. Distinct such classes have disjoint support. Within one common class let g be the gcd of the signed multipliers and set n_i=g m_i, taking g>0. The rational points m_jR_i−m_iR_j are torsion and consequently zero. Bézout gives R=Σ t_iR_i with Σ t_i m_i=1, so R_i=m_iR. Write V=[g]W+R; its map is surjective. It remains to check the functions L([m]V) for different signed nonzero m.

In a putative nontrivial divisor relation choose a signed m of largest |m|=M with nonzero coefficient. Take any S in Z. There is a point V₀ of exact order 3M with [m]V₀=S, including when 3 divides M. Over C write E as C/Λ and choose a lattice basis such that S is represented by e₁/3 or −e₁/3: the nonzero vector of S in (Z/3)² can be carried to (1,0) by an integral unimodular change of basis. With the appropriate sign, e₁/(3M) represents a preimage of exact order 3M. At V₀ the chosen signed factor has a simple zero, since multiplication by m is étale. The opposite −m maps into −Z, which is neither a zero nor a pole. For 0<|j|<M one cannot have [j]V₀ in E[3], as that would require 3M to divide 3j. Thus the chosen factor is isolated, contradicting the divisor relation. This proves the claimed multiplicative independence.

Apply it to the four strip factors with numerator P₁,Q₂ and denominator P₂,Q₁. A nonconstant coordinate forces one numerator map to equal one denominator map. The possibilities P₁=P₂ and Q₂=Q₁ repeat first-column roots in the two rows. The possibilities P₁=Q₁ and Q₂=P₂ force t=1 and therefore equality of the second and third columns since A=B. Each contradicts distinctness at the chosen rational strip. Thus there is no Q-elliptic translate through such a point.

## Finiteness

The rational ambient group is finitely generated. Faltings's Mordell–Lang theorem implies that the Zariski closure of the nondegenerate positive rational strip points is a finite union of abelian translates. Each component is defined over Q since it has a dense rational subset, and contains an actual nondegenerate rational point off its intersections with the other components. A positive-dimensional abelian subvariety of the ambient elliptic product contains an elliptic subvariety over Q, by projecting nontrivially to a factor and using a polarization over Q on the dual map. Translating through the chosen point contradicts the preceding exclusion. The closure is therefore finite. For a full grid, pair its first row with its second and separately with its third. There are finitely many choices of both projective strips. The shared nonzero first entry fixes their relative scaling. This proves both finiteness assertions.
