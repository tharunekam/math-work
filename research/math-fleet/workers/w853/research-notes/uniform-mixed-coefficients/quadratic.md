# Increasing band weights minimize the mixed quadratic coefficient at the uniform matrix

Fix n≥4. Let J have ones off its diagonal and zeros on it. Take two nonnegative nondecreasing lists a₁,…,aₙ₋₁ and b₁,…,bₙ₋₁. A single permutation f of their indices places both lists on the bands of two symmetric Toeplitz matrices A and B, with zero diagonal. Among these placements, the identity minimizes the coefficient of st in per(J+sA+tB). This holds for every pair of increasing lists, including every pair of threshold indicators. In particular it proves the quadratic comparison for the line from J to the distance matrix using a_d=b_d=d−1.

Write S,T for the respective sums of all entries, x_i,y_i for their row sums, R=Σ_i x_i y_i, and H=Σ_ij A_ij B_ij. Let D,E,F be the counts of permutations of n−2 positions avoiding n−4, n−3, n−2 specified distinct fixed positions, respectively. Then

    [st] per(J+sA+tB) = D S T − (4D−2E) R + (2D−2E+F) H.

Indeed, choose an oriented A-edge and an oriented B-edge in distinct rows and columns. The weight of all such pairs is ST−2R+H, by excluding common rows and columns using symmetry. A two-cycle has total weight H. Chains on precisely three vertices have total weight 2(R−H). The remaining disjoint edges have total weight ST−4R+2H. They leave respectively n−2, n−3, n−4 fixed positions forbidden in the smaller matching. This gives the displayed expression, with no factor of two for the mixed coefficient.

For every row i, the multiplicities of successive distances d are nonincreasing. They are the sum of the indicators that a site at distance d is available on the left and on the right. Rearrangement thus gives x'_i≥x_i and y'_i≥y_i, where primes denote a competing placement and unprimed variables denote the natural one. On each endpoint equality holds because every distance occurs once. Therefore S'≥S, T'≥T, R'≥R. Also H'≥H since the product list a_d b_d is nondecreasing and distance d occurs 2(n−d) times.

At every interior row, its contribution from a single band d is at most one third of that band's total mass. If n−d≥3 it has at most two entries in that row and at least six in total. If n−d=2 the band has four entries and at most one per interior row for n≥4. If n−d=1 its two entries lie in endpoint rows. Nonnegative linear combination gives x_i≤S/3 and y'_i≤T'/3 on the interior. Using the zero changes at the endpoints proves

    0 ≤ R'−R = Σ_i ((x'_i−x_i)y'_i + x_i(y'_i−y_i))
              ≤ ((S'−S)T' + S(T'−T))/3 = (S'T'−ST)/3.

Finally D≥E≥F≥0 and 2E≥D. For the latter, interchange the two unrestricted column labels among permutations counted by D. This preserves the first n−4 forbidden positions, and at most one member of each pair fixes the next specified position. Consequently 0≤4D−2E≤3D and 2D−2E+F≥0. The mixed coefficient difference is nonnegative, as asserted.

The linear coefficient also has the natural minimum, by the equal number of completions of each single off-diagonal edge. When the increasing list is strict and its placement changes, the comparison for the linear coefficient is strict. These results concern the first two degrees. For the original permanent, degrees three through n must also be controlled in the outstanding dimensions. Realizing a comparison merely by pairing each natural derangement with a competitor having larger sorted distances fails already at order four for band order (1,3,2).

The independent integer replay coefficient-audit.js multiplies the matrices over the four coefficients 1,s,t,st by a subset recurrence, and compares the result with the edge count above. Run node coefficient-audit.js. It checks 384 placements for pairs of lists, including singleton outer bands and repeated entries, at orders 4–11.
