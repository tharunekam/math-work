# Infinite B₃ sequences with persistent extremal unit-shift correlations

Let F₀ be any nonempty finite positive B₃ set with 1 and 2 absent from F₀−F₀. For an infinite extension enumerated increasingly by f, let F_n be its first n elements and put r_n=|(F_n+F_n)∩(1+F_n+F_n)|. Repetitions are allowed in a pair or triple. The finite upper bound is r_n≤⌊2n/3⌋ whenever 1 is absent from F_n−F_n.

1. There is a B₃ extension retaining F₀ as an initial segment, with 1,2 absent from its differences, f(n)=O(n⁵ log(2+n)), and **r_n/n→2/3 at every prefix**.
2. For every ε>0 there is such an extension with f(n)=O_ε(n⁵), limsup r_n/n=2/3 and liminf r_n/n≥2/3−ε. The growth constants can also depend on the initial segment.

The construction uses local affine parameters, so imposing triple uniqueness costs only a quintic increment per block. It preserves one ordinary integer shift without rescaling across blocks. The construction and growth estimates here are paper proofs.

## A bounded-occurrence parametrization

Use the short matching from [PairSumShiftGap.md](PairSumShiftGap.md). Fix odd m≥5. A block of 3m+1 formal vertices consists of the following expressions, with indices of the b variables read modulo m:

    C + b_i                                      (0≤i<m)
    C + U − 2b_i + 2(i+1)                        (0≤i<m)
    C + 2b_i + 2b_(i−1) − U − (2i+1)             (0≤i<m)
    C + U − 2b_(m−1).

Indeed, start the ordinary path with x_(−1)=U−2b_(m−1), use center b_i at even row 2i and center b_(i−1) at odd row 2i+1, and finally translate all coordinates by C. Each local variable b_i occurs in at most five sites, and each site involves one or two local variables. The all-block triple-sum map is formally injective on multisets, by the cut proof in [PairSumShiftGap.md](PairSumShiftGap.md). Its 2m row equations produce 2m distinct ordinary unit-shift records after any B₃ realization on distinct sites.

Write E_m={±2m} and H_m={±1,±2,±(2m−2),±(2m−1),±2m,±4m}. The same cut proof bounds every nonzero **constant** difference of individual block sites by membership in E_m, and every nonzero constant difference of two unrestricted block pair sums by membership in H_m. The word constant means independent of all of b,U,C. Distinct formal one-sums and pair-sum multisets cannot be identically equal, by padding to a formal triple.

## Future exclusions and mixed triple sums

Choose any strictly increasing sequence of odd m_j≥5 satisfying the growth and separation estimates specified below. Write E_j=E_(m_j), H_j=H_(m_j). Before appending block j, require the old set F to satisfy

    (F−F) ∩ ( ⋃_(k≥j) H_k  ∪  ⋃_(j≤k<l) (E_k+E_l) ) = ∅,
    (F+F−F−F) ∩ ⋃_(k≥j) E_k = ∅.

Choose the first m_j and all subsequent gaps greater than 10(max F₀+1). The invariants initially hold because F₀ avoids differences 1 and 2. The inequalities m_k>m_j and oddness imply

    E_j ∩ H_k = E_k ∩ H_j = ∅                  (j<k),
    E_j ∩ (E_k+E_l) = ∅                       (all j, k<l).

For the first line, among the members of H_k only ±2 and ±2m_k are 2 modulo 4. For the second, a sum of two elements each 2 modulo 4 is 0 modulo 4.

No nontrivial equality of two triples in the old set and symbolic block is identically forced. The common translation coefficient first forces equal numbers of new entries on the two sides. Three new entries on each side give the formal B₃ property. With two new entries on each side, every nonzero constant left by their pair sums belongs to H_j and is excluded by the old difference invariant. With one new entry on each side, a nonzero constant difference belongs to E_j and is excluded by the old two-sum invariant. In the zero-difference alternatives, the two new multisets and the two old multisets must separately agree, using B₃ padding. The all-old case is the induction hypothesis.

There is also no forced violation of the exclusions required after block j. For a difference of individual sites landing in H_k or E_k+E_l for k,l>j, the only new balanced case would be two new sites with constant difference in E_j, already excluded by the modular observations. For a difference of pair sums landing in E_k, two new entries on each side would force an element of H_j. With one new and one old on each side, the old difference would have to lie in E_k or E_k+E_j, both excluded before the step. A comparison with unequal numbers of new sites has nonzero coefficient of C and is nonconstant.

## Integer realization with a quintic increment

Let N=|F|+3m+1 be the final block-end cardinality and M=max F. For the two block-size sequences used below, among the future offsets with absolute value at most B, there are O((log(2+B))²) one-index offsets (E or H, counting each integer once), and O((log(2+B))⁴) two-index offsets E_k+E_l. These estimates are deliberately loose and hold uniformly in the starting index. Constants for the geometric choice may depend on its fixed ratio.

Fix a sufficiently large absolute K. Write W=K N⁵. Choose integers in the ranges

    0≤U≤W,   M+10W≤C≤M+11W,   0≤b_i≤W.

Every new site is strictly above M and at most M+20W. Hence it suffices to exclude future offsets of magnitude at most B=2(M+20W). Irrespective of the block sizes, the proposed increment gives M≤max F₀+20K N⁶ by the previous stages and their strictly increasing cardinalities. Thus, by starting with m₀ sufficiently large after fixing K, there are at most N relevant one-index offsets and N² relevant two-index offsets at every stage. This uses only polylogarithmic target counts with B polynomial in N.

List the nontrivial triple equalities and all the future exclusion violations in the range |h|≤B. Each is an affine integer equation. Identically constant equations on this list are impossible by the preceding argument. Assign U, then C, then the b variables in any order. Resolve an equation at its last variable with a nonzero coefficient. With the earlier variables fixed, each such equation forbids at most one integer at that step.

For a particular b_i, a triple equality using it must include one of at most five specific sites. Counting six possible positions and at most N choices for each other position gives at most 30N⁵. A future pair-sum comparison has at most four positions, so for each specified b_i it gives at most 20N³ choices per offset in E; a future single-difference comparison gives at most 10N per offset. Their combined contribution is O(N⁵).

For either common variable U,C, account only for equations whose b coefficients all vanish. In a triple equality with a new occurrence, choose one such occurrence and a b coordinate in its support. A second new occurrence must contain that coordinate to cancel its nonzero coefficient. There are at most 3m+1 choices for the first site, two coordinates, at most five choices for the second site, at most 30 ordered pairs of distinct positions, and at most N⁴ choices for the remaining positions. Repeated occurrences of the same site are included. This bounds the total by O(mN⁴)=O(N⁵). Triple equalities using no new sites were settled before the stage. For the future constraints one can count *all* quadruples and pairs: N⁴ times at most N two-sum offsets, and N² times at most N+N² single-difference offsets. Thus each common variable also encounters O(N⁵) forbidden integers with an absolute implied constant. Take K greater than these universal counting constants. Each variable then has an available integer in its assigned interval. The resulting set is B₃, has N distinct sites (single-site equality is also ruled out by padding), and satisfies the exclusions for the next stage.

## Choosing block sizes and passing to all prefixes

Put N_j=|F₀|+Σ_(i≤j)(3m_i+1). The terminal prefix retains at least Σ_(i≤j)2m_i=(2/3)(N_j−|F₀|−j−1) records. Distinct records from different blocks cannot give the same integer site because the upper pair-sum multisets from disjoint blocks are different and the union is B₂. The finite odd-shift upper bound gives limsup r_n/n=2/3 whenever (j+1)/N_j→0. Since r_n is nondecreasing, for N_(j−1)≤n≤N_j its ratio is at least r_(N_(j−1))/N_j.

For the first assertion use m_j=2⌊exp(√(s+j))⌋+1 for j≥0 and a sufficiently large fixed integer s. Both the terms and their consecutive gaps are eventually increasing, and the minimum gap can be made arbitrarily large by increasing s (the derivative is increasing for large arguments, and the rounding loss is at most 2). A two-index target of size ≤B bounds m_l−m_k for its larger index l, or bounds the terms themselves for a sum of the same sign. The consecutive gap at l is ≫exp(√(s+l))/√(s+l), so s+l=O((log(2+B))²) whenever such a target is relevant. This proves the stated target counts; the small fixed offsets ±1,±2 in H contribute just four distinct targets. The integral of exp(√x) shows N_j∼12√(s+j)exp(√(s+j)) as j→∞. In particular N_j/N_(j−1)→1. The endpoint lower bound thus gives r_n/n→2/3. Summing the maximum increments, M_j≤max F₀+20KΣ_(i≤j)N_i⁵=O(N_j⁵√(s+j))=O(N_j⁵ log(2+N_j)); the displayed sum estimate follows by comparison with ∫x^(5/2)exp(5√x)dx. Since neighboring endpoint sizes have bounded ratio, this is the claimed bound at every index n.

For the second assertion fix q>1 and take m_j=2⌊Tqʲ⌋+1 with T sufficiently large. The gaps grow geometrically up to bounded rounding error, so the target count follows already from O_q(log(2+B)) possible indices. Then N_j/N_(j−1)→q and Σ_(i≤j)N_i⁵=O_q(N_j⁵). The construction gives f(n)=O_q(n⁵) at every prefix and liminf r_n/n≥2/(3q). Choosing q close enough to 1 proves the assertion.

These sequences establish persistence of the largest possible normalized correlation at a fixed exceptional shift, with polynomially controlled enumeration. Whether a B₃ enumeration can have f(n)=O(n³) is the unresolved Erdős 41 assertion.
