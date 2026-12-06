# Exact affine moment growth ceilings in field degrees one through six

Consider the B₃ construction with parameter a∈K=F_{p^e}, p→∞ at fixed e. The high coordinates come from (a,a²) under any invertible F_p-affine change of coordinates and any digit ordering. They are encoded in radix b comparable to p with b≥p. Physical sites are C+L H(a)+z(a), 0≤z(a)<L, for arbitrary common translation C and L comparable to p^e. Old endpoints are comparable to p^e and new endpoints to p^{3e}; successive blocks are above the old row. For this architecture the exact best attainable lower logarithmic exponents through degree six are

| e | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| exponent | 1/7 | 2/11 | 1/7 | 2/11 | 1/6 | 2/11 |

Each listed exponent is achieved with a uniform power lower bound and positive critical upper density on one infinite B₃ sequence. The upper estimates permit arbitrary low payloads, any subset of graph parameters, arbitrary affine digit mixing, and translations as above. They concern this finite-field encoding family, rather than arbitrary B₃ sets.

## A fibre estimate for the quadratic graph

For any affine t-plane W in K² over F_p, the graph Γ={(a,a²)} satisfies

    |Γ∩W| ≤ 2^e p^{floor(t/2)}.

Indeed let d be the dimension of the projection of W onto its first coordinate. The direct count is at most p^d. The vertical kernel V⊂K has dimension t−d. W specifies that for a in some affine d-space, a² lies in B(a)+V for an affine F_p-linear map B; extend B arbitrarily to an affine map on all of K. For each fixed v∈V, the equation a²=B(a)+v has at most 2^e solutions. To see this, extend scalars to an algebraic closure. The separable algebra K becomes the product of e copies of that closure, so writing coordinates z_i the square has components z_i². The equations express each z_i² as an affine linear combination of the z_j. Their quotient algebra is spanned by the 2^e square-free monomials: replace any squared factor to reduce total degree. Its dimension bounds the number of distinct solutions, since polynomials interpolate freely on any finite family of distinct affine points, by taking products of linear functions separating pairs. Thus the count is also at most 2^e p^{t−d}. Taking the smaller bound proves the estimate.

Fixing all except the t lowest high digits leaves an affine t-plane. An interval of length X in the integers meets at most 2+X/(L b^t) such fibres. Write r=floor(e/3), take t=2r+1, and put X=floor(p^{4e/3+r+1}). Both the new count and the previous endpoint count are O_e(p^{e/3}), giving the universal fixed-degree upper exponent e/(4e+3r+3). In degrees 1,2,4,6 this gives exactly the table entries. The degree-three sharper upper is [CubicFieldMomentObstruction.md](CubicFieldMomentObstruction.md).

## A stronger seven-plane estimate in degree five

For e=5 every affine seven-plane in K² meets Γ in O(p²) points. Let d again be its first projection rank; since the vertical rank is at most five we have 2≤d≤5. For d=2 use the direct p² bound. For d=5 use the vertical-kernel bound 2⁵p² just proved.

For d=3 the kernel has dimension four, so its annihilator provides a nonzero trace-form equation of degree two on the affine three-space of parameters. In fact every nonzero functional of the quadratic moment has form Tr(u a²) with u≠0, and its polar form 2Tr(u a b) is nondegenerate on K. A totally isotropic subspace has dimension at most two in this five-dimensional space; hence the quadratic part cannot vanish on the three-dimensional projection space. The elementary degree bound for zeros of a nonzero polynomial gives at most 2p² sites.

For d=4 there are two independent equations of the form Tr(u_i a²) plus affine terms, where the u_i are independent. On a four-dimensional hyperplane in a nondegenerate five-dimensional quadratic space the restricted form has rank at least three: its radical is contained in the one-dimensional orthogonal complement of the hyperplane. This applies to every nonzero prime-field combination, so both level quadrics are irreducible over the algebraic closure (a product of affine linear factors has quadratic rank at most two), and they are not proportional. The latter also rules out proportionality over the algebraic closure, since their coefficients lie in F_p. Choose a common direction where both leading quadratic forms are nonzero, possible for p>4 by the elementary polynomial zero bound. Make both polynomials monic in that last coordinate by scaling. Their nonzero resultant has degree at most eight in the remaining three variables and thus at most 8p² zeros; each allows at most two choices of the last coordinate. This proves the uniform bound.

Now take X=p¹². Its high integer interval admits O(1) seven-free-digit fibres. The previous count is O(p^{5/3}) and the new count O(p²). Consequently the lower logarithmic exponent is at most 1/6.

## Matching digit orders

Use the low fresh-count marker with all e components of a³, with L comparable to p^e, and b=3p so high and low moment sums have no carries at their digit interfaces. The mixed-count Newton argument of SubfieldMomentGrowth.md extends to any fixed finite-field degree. At every full endpoint the p^e fresh sites restore an old seed count of order p^{e/3} when the next block is chosen at a comparable old height p^e. Constants below may depend on the fixed degree. For degrees one and three, put all square components below all parameter components. Indexing the parameters in ordinary base p, the t-th new site is at most C p^{2e}(t+1), since the finite change from base p to 3p affects only a bounded factor. Together with p^{e/3} old points this yields the exponent 1/7.

For each even e=2u, let K be quadratic over its subfield of size Q=p^u. Group high components in the order internal square, internal parameter, external square, external parameter, with u individual prime-field digits in each group. All Q subfield points have zero external groups. Their t-th site in the base-p parameter indexing is at most C Q³(t+1). For each of the first t external parameter values, all Q internal values occur by C Q⁵t. The old count is comparable to Q^{2/3}, so the same two front estimates as in the quadratic note give X^{2/11} at all heights. This proves the required attainments in degrees 2,4,6; it also gives the same lower construction at every higher fixed even degree without asserting optimality there.

For e=5 write a=i₀+i₁η+⋯+i₄η⁴ in a polynomial basis and let c_j be its square components. Use the ten high digits in increasing significance

    c₀,c₁,c₂,i₀,i₁,c₃,c₄,i₂,i₃,i₄.

The two-dimensional slice i₂=i₃=i₄=0 has c₃=c₄=0, so all p² such points occur by C p¹⁰. The p^{5/3} old vertices cover the X^{1/6} lower bound to that height. The completed p² slice covers up to C p¹². Finally for each of the first t outer index values i₂+p i₃+p²i₄ all p² internal values occur by C p¹²t. This supplies ≫min(p⁵,X/p¹⁰) points thereafter, enough for X^{1/6} up to the full endpoint of order p¹⁵. The seven-plane upper proves optimality in degree five.

More generally, for h≥2, if the high integer labels form a B_{h−1} set, counting short sums in an interval gives O_h(1+(X/L)^{1/(h−1)}) fresh sites up to any physical height X (use its high labels in an interval of length O(1+X/L)). When L and the old endpoint are comparable to q, X=q^{(2h−1)/h} witnesses an absolute ceiling of 1/(2h−1) on the lower logarithmic exponent of this entire class of grafts. This applies to all the carry-free higher-moment encodings in which the high labels recover equal-length sums of h−1 field parameters.
