# Biased extension assignments and a product census bound

Date: 2026-12-04. Author: fleet child pr_audit.

This is a finite mathematical deduction from the assignment-cover hypothesis. It is not a Lean certificate and is not a proof of the Erdős 77 limit. No novelty claim is made.

## Hypothesis

Let U have N vertices, and let F,H be finite families of r-element subsets of U. Suppose that every A⊆U either contains a member of F or is disjoint from a member of H. This is precisely the abstract cover hypothesis in PatternCover.lean. For a graph with no admissible one-vertex extension, F and H can be its red and blue (k−1)-cliques, with r=k−1.

## An exact natural-number strengthening

For every pair of natural numbers a,b,

    (a+b)^r ≤ |F| a^r + |H| b^r.                 (1)

To prove this when a+b>0, take an alphabet of a+b labels, partitioned into a red group of size a and a blue group of size b. Each of its (a+b)^N vertex labelings determines the red-neighbor assignment A. A prescribed member of F is entirely red in exactly a^r(a+b)^(N−r) labelings; a prescribed member of H is entirely blue in exactly b^r(a+b)^(N−r) labelings. The cover hypothesis and the finite union bound therefore give

    (a+b)^N ≤ (|F| a^r + |H| b^r)(a+b)^(N−r).

The cover hypothesis also gives r≤N. Cancel the positive factor (a+b)^(N−r) to obtain (1). If a+b=0 and r>0, (1) is immediate. If r=0, the cover hypothesis forces at least one family to contain the empty set, so 1≤|F|+|H| gives (1), including the 0^0 convention.

Setting a=b=1 recovers the fair-bit bound 2^r≤|F|+|H|.

## The two-color product bound

For r≥1, testing the cover at A=U and A=∅ forces both F and H to be nonempty. Write f=|F| and h=|H|. Dividing (1) by (a+b)^r gives its rational-density form; continuity then gives

    1 ≤ f p^r + h(1−p)^r                    (2)

for every real p in [0,1]. The same inequality follows directly from independent Bernoulli neighbor assignments.

Assume r>1 and set u=f^(−1/(r−1)), v=h^(−1/(r−1)). Substituting p=u/(u+v) into (2) gives

    1 ≤ (u+v)^(1−r),

hence u+v≤1. Consequently uv≤1/4 by the arithmetic-geometric mean inequality, and

    f h ≥ 4^(r−1).                         (3)

For r=1, nonemptiness gives the same conclusion fh≥1. Thus any graph forbidding all one-vertex extensions has

    M_red,k−1 · M_blue,k−1 ≥ 4^(k−2)

for k≥2. This is stronger than the fair-bit total-count bound in imbalanced cases: a lower bound on a sum alone does not control the product from below.

The more precise conclusion for r>1 is

    f^(−1/(r−1)) + h^(−1/(r−1)) ≤ 1.

## Scope

These are census lower bounds for near-maximum cliques. They do not supply the upper bound on the smaller clique census that the mixed-moment recurrence would need to compare Ramsey growth at distant scales. The maximum-order hypothesis has still not been used beyond the local assignment cover.

A potential Lean continuation is to formalize (1) by finite label counting, with an explicit positive-alphabet case for cancellation and a separate zero-alphabet case. It requires no probability theory or analytical import. The real optimization proving (3) can remain a separate component.

## Independent review

The prize_scout agent independently checked the finite labeling count, zero-alphabet and r=0 cases, family nonemptiness, optimizer substitution, reversal for the negative power, and the product deduction. The review found no mathematical defect. This review does not change the note's unformalized status.
