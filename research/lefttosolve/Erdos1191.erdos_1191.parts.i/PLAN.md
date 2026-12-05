# Erdős 1191, part (i)

The registered conclusion asks for liminf zero for every infinite Sidon subset of the natural numbers. The original source counts the positive elements at most x. Its codomain is the extended nonnegative reals. The statement in Root.lean refers to the exact upstream type. The declaration root_iff unfolds the normalized count; the full theorem is open.

## Obligations

1. Use the Sidon condition to count all ordered pairs of distinct elements realizing each positive difference. For length h, pairs in later windows must also avoid all previously used differences.
2. Quantify how this global restriction couples the counts in distinct size ranges. A bound by one fixed positive constant reproduces the classical conclusion. The open step needs arbitrarily small normalized counts arbitrarily far out, or an infinite Sidon construction with an eventual positive lower bound.
3. Transfer a sparse subsequence of positive cutoffs to the exact extended-real lower limit, retaining the square-root logarithm.

The prefix and subsequence arguments can be checked independently. No accepted verdict or proof of the root has been obtained.

[Formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1191.lean#L44) · [Problem and references](https://www.erdosproblems.com/1191)
