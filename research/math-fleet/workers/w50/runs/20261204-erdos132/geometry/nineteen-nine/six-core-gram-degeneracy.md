# Exact collinear specialization guard

For squared distances dᵢⱼ and origin pin 0, the determinant of four times the two-vector Gram matrix is

\[
4d_{0i}d_{0j}-(d_{0i}+d_{0j}-d_{ij})^2.
\]

The function `gramBasis` checks every pair of nonorigin pins in the exact distance field. A nonzero value supplies a noncollinear basis. If every value is zero, any real Euclidean realization has every pin on the line through pin 0 and any other pin. The existing distinct nonzero palette check ensures the pins are distinct.

A fourteen-site configuration with at most eight distances has at most five collinear sites by `collinear-six-eight-seven-nine.md`. The six-core finite grader can therefore discard a field whose six pins have no exact noncollinear basis. The nine-site fourteen-order grader uses the same criterion. A failed search for a modular frame continues to produce an open grade whenever the exact test leaves a noncollinear basis.

The arithmetic-progression regression uses squared labels 1,4,9,16,25 and two additional distinct labels. It has ten zero Gram determinants and is excluded. The six sites of a two-by-three unit grid return basis [1,3]. The executable check is `six-core-gram-degeneracy.cjs`, with its V8 result in `six-core-gram-degeneracy.json`.

The six-core solver also records the actual hereditary index size and its generation, supporting strictly decreasing index refinements. The root Lean theorem remains pending.
