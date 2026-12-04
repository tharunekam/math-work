# Four-generator case of the strong odd bound in dimension five

**Result for 18 points.** Given a dissociated four-tuple D of positive odd integers, consider the unsigned values of its ternary combinations with odd support. Any 18 distinct positive values from this set that include D contain a dissociated six-set. The heights of the generators are unrestricted.

In particular, if an odd set O of cardinality at least 18 has d(O)≤5, its intersection with this unsigned span has at most 17 elements for every dissociated D⊂O of size four. Thus O cannot contain an inclusion-maximal dissociated four-set: if D were maximal, every x∈O would be a signed sum of D, and the odd x has an odd support representation. The computations address the case of four generators, and do not dispose of general dimension-five sets.

## Reduction to three finite branching calculations

Write b∈Z⁴ for the generators. There are exactly four unit classes and 16 triple classes among the nonzero odd-support ternary forms modulo global sign. Each absolute value in the proposed 18-point selection is |v·b| for one of these 20 classes. Choose the four unit representatives for the four members of D and one representative form for every other value. Distinct absolute values require distinct classes. Exactly two triple classes are omitted. Coordinate permutations and independent sign changes of the parameters permute these classes and preserve the mathematical question, which depends only on the selected absolute values and dissociation. All binomial(16,2)=120 omission patterns break into orbits of sizes 24, 48, 48.

For each orbit representative, consider all real parameter vectors b in the initial space S=Q⁴⊗R, retaining only integer vectors whose coordinates are odd. A feasible parameter must satisfy v·b≠0 for every nonzero ternary form on the four generators. For any distinct selected forms v,w, (v+w)·b and (v−w)·b must also be nonzero. These tests guard dissociation of D and distinct nonzero absolute values.

At an internal node take six of the selected forms for which *no* signed combination of nonzero even support vanishes identically on S. Odd support cannot give a relation at any feasible parameter: every selected form evaluates to an odd integer, even after reorienting the signs. A parameter in S where this sextuple is dependent must therefore belong to the union of the proper subspaces obtained by imposing each nonzero even-support combination in turn. The recursion exhausts these finitely many subspaces. If some guard vanishes identically on a subspace it is infeasible. Any integral equation with primitive normal of odd coordinate sum also rules out an odd integer parameter. On a line, its primitive generator must have four odd coordinates for the line to admit an all-odd solution. If these tests pass and one sextuple has no even-support relation identically on the line, the only parameter on the line where it could fail is zero, already infeasible.

Each branch lowers the dimension. All branch normals, restrictions, parity checks, and dissociation tests use integer arithmetic. A sextuple is chosen only after all its even-support sign patterns are tested on the current space. The shuffled ordering selects the next usable sextuple; it does not omit cases. The Python solver canonically represents the subspaces by primitive reduced equations. Equal subspaces at a fixed omission pattern are reused. Its NumPy dot products are performed in signed 64-bit integers. The original normal entries have magnitude at most six, so with at most three independent such rows, a free-coordinate basis vector after primitive normalization is bounded by the largest absolute minor, at most (6√3)³<1123. This keeps all matrix products well inside the signed 64-bit range. Row elimination itself uses Python integers.

The second implementation separately reconstructs the group action and six-point sign patterns. It stores bases for the *space of parameters* and uses normalized exterior coordinates to deduplicate. Its branch order uses a different pseudo-random permutation. It also uses a different parity-pruning rule. Compile with signed-overflow checking as specified below.

## Reproduction

From the repository directory containing this file, run:

    OPENBLAS_NUM_THREADS=1 python search.py 2
    c++ -std=c++20 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined verify.cpp -o four-check
    ./four-check 2

The argument 2 means two omitted triple classes, hence 18 points. For the 17-point variant pass 3, representing three omitted classes. Only completed outcomes in the corresponding logs count.

The original complete Python 18-point run is preserved in first-18.log. It found 68,125, 44,133 and 49,201 feasible lines with explicit dissociated sextuples in the three orbits, respectively. The generalized source search.py supports both 17 and 18 points; the fresh 18-point replay is recorded separately in replay-18.log. This archive contains research verification evidence, not an external prize submission.

## Completed 17-point extension

The same all-height conclusion holds with 17 in place of 18. The three omitted triple classes have 560 possibilities, divided into eight signed-permutation orbits of sizes 16, 48, 192, 48, 96, 96, 32, 32. Both implementations completed all orbits. Consequently, for any set O of positive odd integers with d(O)≤5 and any dissociated four-set D⊂O, at most 16 members of O can belong to the unsigned ternary span of D. If |O|≥17, each such D extends to a dissociated five-set within O. More precisely there are at least |O|−16 choices of one-element extension, since adjoining x fails precisely when x is an unsigned ternary combination of D.

The completed Python and C++ results for both cardinalities appear in RESULTS.json and their corresponding replay and independent logs.
