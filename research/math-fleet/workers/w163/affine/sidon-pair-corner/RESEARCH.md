# Arbitrary Sidon-pair gluing: exact rectangle formula and sharp 1/4 bound

This eliminates the nonlinear APN-pair route to a larger leading quadratic gluing defect. It extends the random-order additive-shear result (3a89a5a9596e488babd690762b953626604577b3), and uses the exact hyperplane gluing theorem (22bedb058672aa97b68d3336f6d24745bdb1f6df). Research only; no claim of external originality or a solution of Erdős 161(i).

Let B,C be nonempty Sidon subsets of an arbitrary binary vector space H, of sizes b,c. Here Sidon means each nonzero pair direction determines at most one unordered pair in each set. Let A=B union (t+C), t outside H. Write J for shared nonzero pair directions and j=|J|. For each a in J, write its unique B pair {x,x+a} and unique C pair {y,y+a}. Let M have one row per a, with ones at its two B endpoints and two C endpoints. Define R with one row per a and columns indexed by B×C; its row has ones in the four rectangle positions (x,y),(x+a,y),(x,y+a),(x+a,y+a).

For s in B+C let X_s=B intersect (C+s), m_s=|X_s|, and S=sum_s(m_s-1)=bc-|B+C|. Then the exact gluing defect is
    delta(A) = bc-|B+C| - rank M - rank R.                        (1)
Moreover, putting L(1)=0, L(2)=1/2, and L(m)=3/4+sum_{i=4}^m 1/i for m>=3,
    delta(A)+rank M <= sum_s L(m_s) <= bc/4.                      (2)
If n_1 counts singleton overlaps and T_large=sum_{s:m_s>=5}m_s, the stronger stability inequality is
    delta(A)+rank M <= bc/4 - n_1/4 - T_large/100.                 (3)
The asymptotic coefficient 1/4 is sharp even for full-size scalar Gold shear graphs. No assumption of graph form, additivity, injective sum map, or equal slice sizes is imposed.

## Proof of the exact formula

Each Sidon slice is saturated: its pair directions identify exactly with complete graph edges, each represented direction plane corresponds to a unique triangle, and the tetrahedron rows generate every relation among the triangle boundaries. The last fact follows by choosing an anchor vertex: each triangle away from the anchor is congruent modulo a tetrahedron row to the sum of its three anchor triangles; the anchor triangles have independent boundary vectors (each has its own non-anchor edge). By the prior exact split theorem, delta(A)=dim(im D_B intersect im D_C)-rank D_I, where I is the shared represented plane set. The two incidence images are the ordinary binary cycle spaces on each complete graph. Their intersection consists of edge assignments on J that have even degree at every B and every C endpoint. Hence its dimension is j-rank M.

For each translation s the edges of the complete graph on X_s are shared pair directions. Each a in J occurs exactly twice among these graphs, at s=x+y and s+a: these are precisely the two alignments of its unique B and C pairs. Consequently sum_s binom(m_s,2)=2j. A plane represented in both slices comes from a unique B triangle and unique C triangle with the same three pair directions. Align the vertices at the intersection of two specified pair directions; the triangles are translates, so the B triangle is in X_s for its unique alignment s. Conversely every triangle on X_s represents a shared plane. Thus the image of D_I is the sum of the ordinary binary cycle spaces Z_s of the complete graphs on X_s, in the coordinate space indexed by J.

We have sum_s dim Z_s=2j-S. The kernel of the sum map from the direct sum of Z_s consists of assignments having the same coefficient on the two copies of every shared edge. The even-degree constraints at a vertex x in X_s are precisely the equations R^T w=0, under the identification of that block position (s,x) with the B×C point (x,x+s). Thus the kernel dimension is j-rank R, and rank D_I=j-S+rank R. Substitution gives (1). This argument works for one-point slices as well. QED.

## Proof of the random-order bound

Order the occupied translations B+C uniformly at random. A rectangle row has nonzero blocks at precisely s and t=s+a in the decomposition of B×C by sums. For each translation s, take the graph on X_s consisting of those pair edges whose other alignment t comes later in the order. Denote its binary incidence rank by r_s. Choose rows with independent projections to their earlier block. Across all earlier blocks these rows are independent: a nonzero relation at the earliest block with a nonzero coefficient contradicts the local projected independence. Therefore rank R>=sum_s r_s for every order.

Fix one overlap X_s of size m, and choose any fixed ordering of its vertices x_1,...,x_m. At a given vertex x_i the translations t_j=s+x_i+x_j (j<i) are distinct and all occupied. The probability that s is later than every one of them is exactly 1/i, since the relative order of these i distinct translations is uniform. If at least one comes later, there is an available edge from x_i to an earlier vertex; choosing one increases incidence rank by one (the new coordinate x_i was not present before).

For m=1 the local loss m-1-r_s is zero; for m=2 its expected value is 1/2. For m>=3 begin with the first three vertices together. Their three pair directions, hence their three other translations, are distinct. The number of them later than s is uniformly distributed on {0,1,2,3}, and the triangle incidence rank is min(k,2). Its expected rank is (0+1+2+2)/4=5/4. Append the remaining vertices by the one-edge rule. No independence between steps is required for linearity of expectation. Therefore
    E[r_s] >= 5/4 + sum_{i=4}^m (1-1/i),
    E[m-1-r_s] <= 3/4 + sum_{i=4}^m 1/i = L(m).
Taking expectations of the block bound and subtracting from S proves the first inequality in (2).

The values L(2)=1/2, L(3)=3/4, L(4)=1 are m/4, and L(m+1)-L(m)=1/(m+1)<=1/4 for m>=4. Also L(5)=6/5=(6/25)*5 and all later increments are at most 1/6<6/25, hence L(m)<=6m/25 for m>=5. Summing these inequalities and using sum_s m_s=bc proves (2) and (3). QED.

For sharpness take the previous nonzero scalar Gold shears of size b=c=q. Their exact S-rank R=q(q-2)/4 and rank M<=2q, so delta/q^2 tends to 1/4. This sharpens the earlier additive-only theorem to arbitrary nonlinear APN functions, arbitrary restrictions of their graphs, and arbitrary binary Sidon sets.

## Scope and next step

Repeated sums between B and C are fully allowed, even overlaps of large size. The obstruction now persists across all Sidon pairs: no nonlinear pair of APN graphs can beat this leading defect coefficient by changing the alignment graph. Repeated directions *within* a slice violate the Sidon assumption and can create more than two alignments per direction. The exact corner formula then needs a higher-multiplicity version rather than an ordinary rectangle row. That is the next genuinely open route. The main Ramsey endpoint is still not proved; even a sharp quadratic defect theorem alone does not construct a superior 3-uniform coloring.

The exact audit checks the formula with independently enumerated common plane rows, corner rows, endpoint rows, and full anchored tetrahedron ranks on small instances. It includes arbitrary Sidon sets, random affine simplexes, non-additively related APN graph pairs, restrictions, and scalar sharpness. It also checks the local clique forest lower bound and random-order block rank. The source has been executed twice in V8 and the exact output is saved. Lean candidates address only the numerical induction in (2),(3); no full theorem or official root proof is kernel-verified.
