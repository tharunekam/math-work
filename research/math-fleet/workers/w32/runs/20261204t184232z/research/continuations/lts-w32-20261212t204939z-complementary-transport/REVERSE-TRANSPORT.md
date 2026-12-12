# Reverse mixed edges remove the added-translation hypothesis

Research-only stronger conclusion for the explicit complementary transport family. The first construction inserted u+2 gamma_i in addition to u. That insertion is unnecessary: take the core numerator masks using only u and v-gamma_j from every ordered witness. Then n<=2g(g-1)|H|. By B=A+1, the reverse edge from b-1 in A_j to a+1 in B_i is always present. Its difference is -(a-b)-2. Its squared label is the same as that of the added shifted edge in the original proof; the same exact denominator and strict monotonicity arguments apply. Thus

    K >= binom(g,2)|H| >= n/4

for the core family. The original enlarged construction still has K>=n/6. There is no need to add points solely to create the obstruction. Both proofs count actual edges, and the reverse edge is a mixed pair, not an intra-color pair.

## Prime-power generalization

Let A be any finite rational-coordinate mask, B=A+d with d an integer vector, disjoint from A. Suppose a selected cross edge z=a-b=w/q has integral squared norm L, with q>0 odd and gcd(w_x,w_y,q)=1, and gcd(N(d),q)=1. The reverse edge (b-d,a+d) belongs to A x B. Its squared label is

    N(z+2d) = L + 4 N(d) + 4 (w dot d)/q.

For each p|q, w mod p is nonzero and isotropic (N(w)=q^2 L). An isotropic nonzero vector over F_p cannot be orthogonal to a nonisotropic vector. Indeed w_x is nonzero (otherwise w_y^2=0), and

    w_x^2 N(d) = (w dot d)(w_x d_x-w_y d_y) + N(w) d_y^2.

The left side is nonzero mod p, hence w dot d is nonzero mod p. Since q is odd, 4(w dot d) is coprime to q, so the reverse label has *exact* reduced denominator q, including every prime power. This works for arbitrary rational masks and does not assume Gaussian squarefree supports or a special choice of orientation. In particular different exact coordinate denominators of integer-norm cross displacements force different reverse labels. If q is fixed and the selected integral distances sqrt(L) have pairwise gaps >4|d|, their reverse distances lie in disjoint intervals by the triangle inequality, so those also force distinct labels. For the real odd witness list of the explicit construction, the stricter gap hypothesis is unnecessary by the fixed rotation and monotonic quadratic. This does not assert a linear bound for all translated masks, only the explicit family and the stated denominator/gap criterion.

## Review and experiments

The core and enlarged Python variants enumerate complete cross palettes, not just the transported witnesses. Both generate 1040 actual ordered transport certificates and 520 distinct reverse labels summed over cases. The independent JavaScript replay reconstructs the masks using centered rational coordinate numerators and extended-Euclidean inverses, then computes labels by the rational formula Q*N(a_num P_j-b_num P_i)/(P_i P_j)^2 rather than the Python scaled Cartesian integer difference. It checks the full reverse edge, exact denominator, all controls, spectrum gcd and effective subperiod radius for all 32 configurations. The enlarged and core complete edge counts are respectively 650694 and 305399, and each of four controls in each configuration has the same number of edges. All 32 n/K/best-control triples match the Python results. All 32 configurations have gcd one and raw normalized radius below Q. Core improves over all four matched controls in only 9 of 16 cases; enlarged improves in all 16. This corrects any inference that the positive relative improvement is inherent to the transport mechanism. The control rotates each B class by a unit, preserving all individual endpoint radii, denominator classes, quotas and disjointness but breaking the same-translation relation. It is not a grid comparison.

Python core executed SHA256 b3da804b77959efa865944ffe58386dfc2417b984596b2b5174641308c51b555; generated core results SHA256 6a375fdbc4fb194fb5b6c8e88c726829ca6dca84eb2ef94b71887d757cf5f7f1. JS results include exact big integer Q/radius as strings. The JS replay includes all complete actual cross edges, not merely representative edges. No external reviewer participated; this is same-worker separate arithmetic and proof review. The prime block choices, sparse witness list, centered representatives and controls are discretionary. Four elementary Lean interfaces are provided but have not been compiled here. No local Lean available; aggregate owned by generation 152. No full root proof or acceptance.
