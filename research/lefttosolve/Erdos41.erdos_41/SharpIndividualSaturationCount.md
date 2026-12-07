# Exchange stability and the sharp number of blocked B₃ insertions

Let F be a finite B₃ set of m nonnegative integers. Count an integer as unavailable when it is already in F or adjoining it destroys B₃. The sharp universal maximum, over unrestricted locations of the old sites, is
\[
S(m)=m+9\binom m2+19\binom m3+20\binom m4+10\binom m5.
\]
For m=1 through 10 this gives 1, 11, 49, 154, 395, 881, 1771, 3284, 5709 and 9415. The count includes the old sites. For fresh rejected sites alone subtract m. No optimal rank sequence or interval constraint on F is needed.

An unavailable fresh value x belongs to a nontrivial equality between triples in F∪{x}. Cancel common terms and orient so the positive multiplicity of x is k. Then kx is a sum of j old sites minus a sum of j−k old sites on disjoint supports, with 1≤k≤j≤3. Conversely every such expression, if integral and fresh, gives a genuine collision after padding the two sides to length three. The cases in which rational affine coefficient vectors are proportional are counted only in their reduced denominator. The coefficients always sum to one.

| Reduced denominator and multiplicities | Two-site support | Three-site support | Four-site support | Five-site support |
| --- | ---: | ---: | ---: | ---: |
| k=1, j=2 | 2 | 3 | 0 | 0 |
| k=1, j=3 | 2 | 9 | 16 | 10 |
| k=2, j=2 | 1 | 0 | 0 | 0 |
| k=2, j=3 | 2 | 6 | 4 | 0 |
| k=3, j=3 | 2 | 1 | 0 | 0 |

The entries count forms on one fixed support of the indicated cardinality. For example, when k=1,j=3, the positive multiplicities are 3, 2+1, or 1+1+1 and the negative multiplicities are 2 or 1+1. Disjoint sign supports give 2,9,16,10 forms according to total support. The old-site coordinate projections supply the remaining m forms. This proves the upper bound.

For equality take a_i=T+6·64^i for i from zero to m−1 and T=18·64^(m−1). The old row is B₃ by uniqueness of base-64 digits. Each reduced affine form evaluates to an integer of the form T+Σv_i64^i, with v_i equal to six times its rational coefficient. These integers are all positive: the total magnitude of the negative part of v is at most twelve. The coefficients v_i lie between −12 and 18. Two different forms therefore evaluate to different values by successive reduction mod 64, since each coefficient difference has magnitude at most thirty. Every nonprojection form is consequently fresh and genuinely forbidden. The script primitive_saturation_count.cjs enumerates the forms independently by padded triples, checks the support polynomial and tests every nonprojection witness by direct sorted triple sums.

## Application to all Pareto-minimal rows

Fix a finite increasing prefix ending in L and consider every admissible suffix of a specified length, ordered coordinatewise. In a Pareto-minimal row, remove any unfixed site z. If a fresh integer L<y<z could be inserted into the remainder, sorting after the replacement would give another legal row of the same length, coordinatewise no larger and strictly smaller in at least one position. Thus z is the least admissible fresh site above L in that remainder. This condition applies separately to every unfixed site. Simultaneous coordinated improvements are tested by the full Pareto frontier.

In particular, for a normalized n-site Pareto row starting at zero, delete its maximum z, leaving m=n−1 sites. Every integer below z is unavailable, including zero. Hence z≤S(n−1), an explicit quintic bound for every Pareto-minimal row at that rank. For a prescribed b-site prefix ending at L the same argument gives z≤L+1+S(n−1)−b, since all b fixed sites are unavailable and lie at or below L. Thus feasibility for an arbitrary vector of integer rank deadlines has a finite search domain depending polynomially on the rank for each fixed prefix. The sharp count S(m) concerns arbitrary B₃ location sets. The resulting Pareto horizon is an upper bound.

The same exchange principle applies to a lexicographically least infinite B₃ row obeying an increasing deadline. Inserting a missing y and removing a later chosen z reduces the first changed coordinate and decreases or preserves every coordinate. Therefore each missing y remains blocked after deletion of any later site in the canonical row. In particular the family of obstructions for the hole y must include a witness avoiding each chosen later site. This is stronger than ordinary saturation of each hole in the full set. It does not assert that one finite witness simultaneously avoids all later sites.

If the cardinalities of the finite Pareto frontiers are bounded, their monotonicity makes them eventually constant. Beyond the stabilization rank, every minimal row must be the greedy continuation of one of the finitely many faces at that rank, by SuffixPareto.minimal_child_iff. Any infinite B₃ row dominates one of these finitely many rays at all coordinates. Indeed for each finite prefix choose a corresponding face below it; if every ray exceeded the row somewhere, the largest of finitely many first failure coordinates would contradict finite-prefix coverage. FiniteParetoRays.deadline_iff records the finite-pigeonhole implication for arbitrary infinite deadlines. The bounded-width hypothesis is separate from the finite numerical results.
