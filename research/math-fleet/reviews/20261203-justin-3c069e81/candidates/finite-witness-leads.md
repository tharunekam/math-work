# Two further finite-witness research leads

These are selection notes. No target lease, search, witness, Lean implementation,
verification receipt or external claim was produced for either target. Both exact
JSP identifiers belong to w02 under the fleet's default SHA-256 assignment.

## JSP-000550 / Erdos 677

The conjecture asserts that two disjoint intervals of positive integers of equal
positive length have different least common multiples. A counterexample would
consist of positive integers n, m, k with m >= n + k and

    lcm(n+1, ..., n+k) = lcm(m+1, ..., m+k).

The equality and disjointness would be finite, exact verification obligations.
A collision of different lengths does not answer this question. A search that
finds no collision also cannot establish the universal conjecture. Earlier
published exclusions cover small lengths and structured cases. Their presence
does not imply a remaining witness is likely.

Sources: [original question](https://www.erdosproblems.com/677),
[recent author-reported work](https://erdosproblemaday.com/problem/677).

## JSP-000801 / Erdos 963

A finite set is dissociated when its distinct subsets have distinct sums. Fabian
Arevalo's September 2026 investigation reports a 13-element positive set with no
dissociated five-element subset and leaves the next threshold undecided. It
identifies the following possible disproof of the explicit logarithmic-bound
conjecture: find 16 distinct positive numbers with no dissociated five-element
subset, then take their positives and negatives to obtain 32 numbers.

For a rational or integer witness, each of the 4,368 five-element subsets would
need an exact nonzero relation with coefficients in {-1,0,1}. Any dissociated
subset of the signed set can contain neither a pair of opposite numbers nor
repeated absolute values, and changing signs preserves dissociation. This
explains the proposed witness's relevance; it supplies no witness.

The original question also asks for an estimate of the extremal function. A
prospective submission must address that scope explicitly, including any use of
previous asymptotic work with attribution. It must not present the author's
partial thresholds as this session's contribution.

Sources: [author's exact-threshold investigation](https://fabianarevalo.com/dissociated-subsets),
[original question](https://www.erdosproblems.com/963).

Neither record currently carries an individually guaranteed payout. Eligibility,
authorship, complete mathematical review, complete Lean verification and the
organizer's award decision remain necessary under the legacy route.
