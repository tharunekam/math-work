# Weak B₃ Minkowski summands and monotone circuit complexity

Call A⊆ℤ weak B₃ if no six distinct vertices have equal alternating three-sums. For nonempty finite B,C with B+C⊆A and |B|,|C|≥3, the whole sumset B+C is an arithmetic progression of exactly five or six sites. Both lengths occur. This classifies the exceptions to the usual Sidon parallelogram obstruction and gives a linear circuit lower bound for every finite six-distinct weak row.

## Three sites on each side

Translate B,C to start at zero, and first take triples B={0,u,u+v}, C={0,s,s+t} with all gaps positive. Write gᵢⱼ=bᵢ+cⱼ with indices 0,1,2. The three cells in any permutation diagonal have the same sum. For any two disjoint permutation diagonals the six values must therefore include a repetition. Equalities within one row or column are impossible by strict increase. In each of the following lines compare the two given diagonals, expressed as triples of column indices in row order. Ordering the nine cells gives the indicated necessary alternatives.

| First diagonal | Second diagonal | Possible coincidences |
|---|---|---|
| 021 | 102 | u=s or v=t |
| 012 | 201 | u=t, u=s+t, or u+v=t |
| 012 | 120 | v=s, v=s+t, or u+v=s |

For example the second pair uses (0,u+s,u+v+s+t) and (s+t,u,u+v+s), whose only possible repeated values are s+t=u, s+t=u+s and s+t=u+v+s. In the third comparison the calculation is symmetric. In the first, equalities between some increasing diagonal and itself are excluded automatically; directly its two lists are (0,u+s+t,u+v+s) and (s,u,u+v+s+t). The only internal coincidences are u+s+t=u+v+s or s=u.

If u=s then t∈{u,u+v} and v∈{u,u+t}. Both large alternatives simultaneously contradict positivity. This forces either four equal gaps, or a single doubled gap among v,t with the others equal. If v=t the same reasoning after reversing both triples allows the doubled gap in u or s. Thus, in units of a common positive integer d, the four gaps are either all ones or consist of three ones and one two. Their sumset is an arithmetic progression of length five or six.

## More sites

With C fixed, if some three elements of C do not form an arithmetic progression, their two gaps must be d and 2d in some order by the triple classification. Then *every* three-element subset of B is an arithmetic progression of step d. In particular |B|=3. If C is the fixed three-site progression of step d, every triple selected from B lies on that same d-lattice and has diameter at most 3d by the classification. Thus |B|≤4. If equality holds, B is the consecutive four-site progression of step d. Applying these statements to either factor shows that with both sizes at least three the possibilities are 3×3 and 4×3 up to interchange. In the four-site case, choose its non-arithmetic triple and conclude that C must be exactly three consecutive sites with the matching step. Hence the global sumset is a progression of length five or six. Conversely every subset of a six-term arithmetic progression is weak B₃: for length six any sextet must use the entire progression, whose index sum 0+1+⋯+5=15 is odd. This also verifies the finite classification.

A shorter exclusion for the 5×3 case uses x=min B, z=max B, c₀<c₁<c₂ in C. For each interior y, the two equal-sum triples

    (x+c₀, z+c₁, y+c₂)     and     (x+c₁, z+c₂, y+c₀)

force y+c₀=x+c₁ or y+c₂=z+c₁, by ordering the six values. At most two interior y can meet these conditions. For B of size four its two interior points must realize both possibilities. Keeping c₀,c₁ fixed and changing c₂ rules out four C sites.

## Arbitrary monotone sum-product circuits

Allow an arithmetic circuit with arbitrary nonnegative monomials as atoms and binary additions or multiplications over nonnegative reals. The output polynomial has exactly A as its exponent support. Values of positive coefficients do not matter; there is no cancellation. The identical argument applies to unions and Minkowski sums of finite integer sets with singleton atoms. Discard zero or unused gates. Let S_g denote a gate's support, and C_g the offsets occurring outside a distinguished occurrence of g in a monomial derivation of an output term. Unfolding a DAG into its computation tree proves S_g+C_g⊆A for all useful gates: replace the monomial at the distinguished occurrence, holding all other choices fixed. Hence |S_g|≥5 implies |C_g|≤2.

Fix an output exponent and one parse producing it. While the current selected gate has support of size at least five, descend to a selected child of size at least five if one exists. If none exists, charge the exponent to that gate. If it is an addition, a charged exponent comes from one of its at most two small chosen branches, with at most eight gate terms in total. This remains true if another unchosen branch is large. If it is a product, both children have at most four terms. When one factor has at most two terms their product has at most eight; when both have at least three the classification gives at most six. Each of these at most eight gate terms contributes to at most two final exponents. Consequently an output with n≥5 sites needs at least ceil(n/16) binary gates. Coefficients, support degrees and sharing are unrestricted. The bound for n≤4 may be stated separately.

For an ordinary Sidon support the sharp monotone *addition* count is n−1, even with an arbitrary number of products and free monomial atoms. Two sites in each summand would yield (b₀+c₀)+(b₁+c₁)=(b₀+c₁)+(b₁+c₀), with different multisets even when the two inner sums coincide. Consequently every useful product has a singleton child, and every support containing at least two exponents has a unique external offset. Form a graph on output exponents: for each addition gate with at least two support terms add at most one edge joining a representative of each child at the gate's unique offset. By induction on gate order the translate of each gate support by any of its external offsets is connected. A singleton is connected, a product passes through to its non-singleton child up to a shift, and an addition joins two previously connected pieces. Thus the final n-point graph is connected and used at least n−1 edges. A sum of monomial atoms attains the bound. The use of Sidon supports in monotone-circuit lower bounds is classical; see S. Gashkov and I. Sergeev, *A method for deriving lower bounds for the complexity of monotone arithmetic circuits computing real polynomials*, https://www.mathnet.ru/links/6bce1fec46a37b2204517aaf47e3b2b7/sm7904_eng.pdf .

The circuit result concerns generation of the exact finite support. The complete unrestricted infinite Erdős 41 remains open here. The elementary gap alternatives and five-by-three obstruction have a separate Lean source in finite-packing/WeakMinkowskiGrid.lean. The finite independent regression in verify_context_free_sidon.js checks all normalized 3/4-site factor pairs in [0,12].
