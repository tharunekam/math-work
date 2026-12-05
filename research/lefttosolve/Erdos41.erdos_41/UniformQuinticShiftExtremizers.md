# Infinite B₃ sequences with persistent extremal unit-shift correlations

Let F₀ be any nonempty finite positive B₃ set with 1 and 2 absent from F₀−F₀. For an infinite extension enumerated increasingly by f, let F_n be its first n elements and put r_n=|(F_n+F_n)∩(1+F_n+F_n)|. Repetitions are allowed in a pair or triple. The finite upper bound is r_n≤⌊2n/3⌋ whenever 1 is absent from F_n−F_n.

There is a B₃ extension retaining F₀ as an initial segment, with 1,2 absent from its differences, satisfying simultaneously

    f(n)=O_(F₀)(n⁵),       r_n/n → 2/3 at every ordinary prefix.

The construction preserves an ordinary integer shift without rescaling across blocks. A scan of disjoint intervals handles one-new-vertex collisions using their persistence as the old set grows. Collisions involving more new vertices have a lower local parameter count. The infinite construction and its growth estimates are paper proofs.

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

## Scanning integer intervals with a global quintic budget

Use m_j=2⌊exp(√(s+j))⌋+1, j≥0, with a sufficiently large fixed integer s. The consecutive gaps can be made arbitrarily large by increasing s. For offsets of absolute value at most B, there are O((log(2+B))²) distinct one-index offsets E or H and O((log(2+B))⁴) distinct two-index offsets E_k+E_l, uniformly in the current stage. For a two-index offset, the consecutive gap immediately before its highest index l is at most B in absolute value, since it is no larger than m_l−m_k. That gap is ≫exp(√(s+l))/√(s+l) for l>0, so s+l=O((log(2+B))²). The nonconstant one-index offsets give the same conclusion directly; ±1,±2 contribute a fixed four values.

At stage j put m=m_j, N=|F|+3m+1, and W=KmN⁴ for a large fixed integer K. Maintain an integer cursor after all intervals already tried, initially max F₀. From that cursor L inspect successive disjoint intervals

    I=(L,L+20W] ∩ Z,          V(F)=3F−2F.

Here 3F−2F consists of all sums of three old vertices minus two old vertices, with repetitions allowed. If |I∩V(F)|>W/10, skip the interval and advance the cursor by 20W. Otherwise use the interval to place the new block and advance the cursor by the same amount. With F finite the scan always finds an interval passing the count test.

Every skipped interval has length at most 200 times the number of permanent forbidden sites it contains. The intervals from all stages are disjoint, and all previously forbidden sites lie in V(F) because the sets F increase. At the current stage, the cumulative length of all rejected intervals, including rejections during the present scan, is therefore ≤200N⁵. The total lengths of the successful intervals, including the interval about to be used, are at most

    20K Σ_(i≤j) m_i N_i⁴ ≤ 20K N⁵,

where N_i is the endpoint cardinality at stage i and Σm_i≤N. Consequently every coordinate to be chosen is bounded by max F₀+(200+20K)N⁵. This estimate holds before selecting any parameters in the passing interval.

Choose integer parameters in

    0≤U≤W,     L+10W≤C≤L+11W,     0≤b_i≤W.

Every new site lies in I, strictly after the old set. To impose the future exclusions, take B=2(L+20W). The preceding bound on B and the polylogarithmic target counts show there are at most m relevant one-index offsets and at most m² relevant two-index offsets, at every stage after taking s sufficiently large. Indeed N=O_F₀(m log(2+m)) uniformly for these block sizes (sum the increasing sequence using the integral of exp(√x)). Take K first, then s large enough to absorb all constants and the initial segment.

Make a list of the nontrivial triple equalities and the future exclusion violations with |h|≤B. Identically constant equations on this list are impossible by the earlier argument. Assign U, then C, then the b variables in any order. A nonconstant affine equation is resolved at its last variable having nonzero coefficient and forbids at most one integer there. The following bounds leave a value available at each step.

* **Triple comparisons with exactly one new occurrence.** These require only that the indicated new site avoid V(F). Every site involves a local b, so such an equation is never resolved at U or C. For a particular last local variable b_i there are at most five relevant affine site expressions. Once the earlier variables are fixed, each of these sites is injective as a function of b_i and stays in I throughout its range. The number of excluded integers is at most 5|I∩V(F)|≤W/2, irrespective of how many ordered quintuples represent each forbidden site.
* **Triple comparisons with at least two new occurrences.** If resolved at b_i, there are at most five choices for a site containing it, at most 3m+1 choices for a second new occurrence, at most 30 ordered position pairs, and N⁴ choices for the other entries. This gives O(mN⁴) excluded integers. Repeated sites in distinct positions are included.
* **Triple comparisons resolved at U or C.** Here all b coefficients vanish. Select a new position, its site (at most 3m+1 choices), and one of its at most two local coordinates. Some second new occurrence must contain that coordinate in order to cancel it. There are at most five choices for this site and N⁴ choices for the other positions. Allowing both position choices gives O(mN⁴) total comparisons.
* **Future offsets.** For every variable it suffices to count all pair-sum comparisons at the at most m two-sum offsets and all single-difference comparisons at the at most m+m² single-difference offsets. This gives at most mN⁴+(m+m²)N²=O(mN⁴).

All constants in these counting bounds are absolute. Choose K greater than twice the sum of their constants. Each variable then loses fewer than the W+1 integers in its interval, even after charging W/2 for the one-new-vertex comparisons. The integer block satisfies the new B₃ and future exclusion invariants. Single-site collisions are also ruled out by padding to triples. The scan bound gives max F_j≤max F₀+(200+20K)N_j⁵ at *every* endpoint.

## The correlation limit at every prefix

The terminal prefix retains at least Σ_(i≤j)2m_i=(2/3)(N_j−|F₀|−j−1) unit-shift records. Distinct records from different blocks cannot give the same integer site because their upper pair-sum multisets belong to disjoint blocks, and the union is B₂. By the finite odd-shift bound r_(N_j)≤2N_j/3. Integrating exp(√x) gives N_j∼12√(s+j)exp(√(s+j)), so (j+1)/N_j→0 and N_j/N_(j−1)→1. For N_(j−1)≤n≤N_j, monotonicity yields r_n/n≥r_(N_(j−1))/N_j, proving r_n/n→2/3. Also f(n)≤max F_j=O(N_j⁵)=O(n⁵) throughout the block. This yields the simultaneous quintic and extremal-correlation assertions.

[verify_uniform_quintic_shift_extremizers.py](verify_uniform_quintic_shift_extremizers.py) checks 15,530 formal one-, two- and three-sum multisets and three actual integer block extensions. Its finite samples illustrate the affine and invariant checks. The interval-scan growth bound follows from the proof above.

The critical cubic enumeration f(n)=O(n³) remains the unresolved Erdős 41 assertion.
