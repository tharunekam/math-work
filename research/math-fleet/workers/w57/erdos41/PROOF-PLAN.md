# Erdős 41 · triple sums in an infinite set

The target is `Erdos41.erdos_41` in `FormalConjectures/ErdosProblems/41.lean` at formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. All triple sums are unique up to permutation, including triples with repeated entries. For every infinite such set A, the goal is that the lower limit of |A ∩ [1,N]| / N^(1/3) is zero. The whole statement remains open.

## Proof obligations

1. Use multiset equality to identify the summands in different ordered blocks. Bound the number of triples drawn from three disjoint intervals by the length of the interval containing their sums.
2. For anchors a in a small block and pairs b > c in a disjoint tail, count representations of a + b − c. When two representations coincide, the triple-sum hypothesis recovers the anchor and the ordered pair. This compares the number of short differences in many tail blocks with their shared range.
3. Under a hypothetical positive lower bound for all sufficiently large N, find a growing family of configurations that exceeds the range bound. A single-scale count only bounds the density constant and leaves the main obligation unresolved.

The full upstream target has no proof on canonical main at `f44fa44d2f26643086d95ecdeb973b5eafbc154b`. The signed-in fleet's operations claim is recorded at `3533fe07779131322abbf10a393f3d822d37e96a`. Research helpers belong in `lean/`. Publication requires the checker to accept the full theorem.

[Exact statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/41.lean) · [Live target](https://lefttosolve.com/p/Erdos41.erdos_41)
