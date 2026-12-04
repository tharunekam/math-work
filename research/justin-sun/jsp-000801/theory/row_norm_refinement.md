# A smaller certified interval for the six-element extraction problem

In dimension five the integer model proposition in finite_height.md gives the stronger bound

    max Q ≤ 32199.

In the first-failure rank-one odd case the primitive odd model has maximum ≤21475. The distinction matters because the general model need not remain odd.

## Dot-product restriction

Each signed relation row U is a sum of at most six ternary vectors from different antipodal classes in dimension five. Distinct x∈P have different positive evaluations v_x·b, so no two representation vectors agree up to sign. Discard zero rows and divide U by g=gcd(U) to obtain a primitive row u. Simultaneously permuting and reflecting coordinates, assume 0≤u_1≤⋯≤u_5≤6. Each representation class remains a nonzero ternary antipodal class under these transformations.

Write V for all 121 such classes, choosing either representative per class. Taking the scalar product with u and applying the triangle inequality gives

    ||u||² ≤ g||u||² = u·U ≤ sum of the six largest |u·v|, v∈V.

In an all-odd original configuration with odd basis entries, every v_x has odd support, so V may instead consist of the 61 odd-support classes. The coordinate reflections and permutations preserve this restriction. For sorted five-tuples in {0,…,6} satisfying the displayed necessary inequality and gcd=1, exact enumeration gives the following squared norm bounds.

| Classes | Maximum squared norm allowed | Sorted tuple at maximum |
| --- | --- | --- |
| All | 120 | (3,5,5,5,6) |
| Odd support | 98 | (0,1,5,6,6) |

The enumerator also verifies ||w||²≤17 for each sorted-gap row w, using at most two distinct classes and omitting the primitive requirement; the gap from zero only uses one. Every sign constraint on the basis has squared norm at most five. A direct proof for a two-term gap notes that five coordinatewise absolute values equal to two would make the two vectors antipodal, which the positive distinct evaluations prohibit.

## Height

Divide each equality row of the active matrix by its gcd, keeping its right side zero. With t tight inequality rows, the cofactor expansion for each evaluated coordinate contains t terms. Each determinant has one row of norm ≤√5, 5−t equality rows of norm ≤√120 and t−1 remaining inequality rows of norm ≤√17. Hadamard's inequality gives

    |v_x·B| ≤ t √5 (√120)^(5−t) (√17)^(t−1).

The ratio of the expression at t+1 to its value at t is (t+1)/t · √(17/120), which is less than one for every t≥1. Thus |v_x·B|≤√5·120², and integer rounding gives 32199.

For the separately established first-failure odd case in dimension five, the four independent short equality rows have common kernel spanned by the primitive odd basis vector b. Their signed cofactor vector is a nonzero integer multiple of b. Hadamard applied to these four primitive rows and v_x gives |v_x·b|≤√5·98² and hence the asserted 21475. This part uses the [rank-one first-failure condition](https://erdosproblems.ai/wiki/research/erdos_963/parity_fibers).

The integer verifier verify_row_bounds.py and its output row-bounds-certificate.json accompany the argument. The finite enumeration is only over the five-dimensional row patterns entering the height estimate. It does not test the full configurations in either interval.
