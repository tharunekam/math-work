# Least factors at a single input

For even input take the 830 admissible odd shifts in the existing finite search through 10^13. For odd input take the 840 admissible even shifts. The searches exclude every cover of the respective set by one residue per prime at at most 24 distinct odd primes.

For an even integer n at least 8,369,910,540,206, or an odd integer n at least 8,797,769,637,365, each selected difference n−u is an odd integer at least three. These thresholds are the largest selected shifts plus three. Form the set of the least prime factors of all the differences. If the set had at most 24 elements, choosing n modulo each of those primes would cover every shift. In fact, for each u its least prime factor divides n−u, so u has exactly that chosen residue. This contradicts the finite exclusion.

Consequently every such input has at least 25 distinct least prime factors across these particular differences. If the composite differences alone have at most 24 distinct least factors then one difference is prime and gives the registered representation, with the stipulated parity. At a counterexample all 25 must come from composites. This pointwise implication uses the finite shifts and numerical thresholds directly.

The illustrative number 25 uses the exhaustive C++ searches recorded in [the even case](../cover-strengthening/even24-wide.json) and [the odd case](../cover-strengthening/odd24-wide.json). The accompanying Lean source proves a general implication from an abstract finite-cover bound. Its checker verdict is pending.
