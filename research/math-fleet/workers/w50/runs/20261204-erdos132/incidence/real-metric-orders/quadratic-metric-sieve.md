# A discriminant sieve for real quadratic metrics at two and three

For every squarefree integer 2≤s≤10,000, consider all planar configurations whose normalized squared distances lie in Q(√s). The signed, dyadic cubic and ternary fourth-root theorems together prove Erdős 132's first assertion, at every cardinality n≥5, for 3,665 of the 6,082 such fields. All squarefree s from 2 through 13 pass. The remaining values below 101 after this arithmetic sieve are 14, 21, 23, 30, 35, 46, 47, 62, 69, 71, 77, 78, 93, 94 and 95. These are remaining coordinate-field possibilities, without any construction of a one-rare point set.

Let Δ be the fundamental discriminant of F=Q(√s). A one-rare example needs a quadratic CM coordinate field E/F that is unramified at every finite place. Its only possibilities, by real-quadratic-metric-discriminants.md, are E=Q(√u,√v) for coprime negative fundamental discriminants u,v with uv=Δ. At a rational prime l write χ_u(l),χ_v(l) for the quadratic splitting symbols (0 for ramification). A prime of F with residue field F_l is inert in E/F exactly when both symbols are −1, or one is −1 and the other 0. If both are −1 then l splits in F and the common unramified quadratic local field lies over each of its places. If one is zero, l ramifies in F and the other factor is unramified quadratic, which remains inert after the ramified quadratic base change. In the remaining cases either l has no degree-one place of F or the degree-one places split in E.

Drop all pairs with the above inert condition at 2 by dyadic-four-field-theorem.md. Also drop those at 3 when neither u nor v equals −3: then E does not contain a primitive third root, so the configuration cannot contain an equilateral triangle, and ternary-fourth-root-obstruction.md applies to the norm-one residues in F₉. If every candidate is removed, that F is covered for all n. No computation of a fundamental unit, class group, height, number of sites, or metric coefficients is needed.

| First test disposing of the whole field | Squarefree s≤10,000 |
| --- | ---: |
| No unramified CM candidate | 1,509 |
| Degree-one dyadic condition (after the first test) | 1,228 |
| Degree-one ternary condition (after both previous tests) | 928 |
| At least one candidate survives all three tests | 2,417 |

There are 9,520 candidate pairs over the 6,082 fields before local screening. As an infinite example the ternary test alone covers F=Q(√pq) for any distinct primes p,q congruent to 7 modulo 12. The two negative fundamental discriminants in its unique candidate are −p and −q, both nonsquares modulo three. Neither is −3. The earlier dyadic test need not exclude their compositum: if both primes are 7 modulo 24 then both imaginary fields split at two. For example Q(√217) (7·31) is settled at the ternary place. These infinite families overlap the other arithmetic criteria in the earlier notes.

Run `node quadratic-metric-sieve.mjs` to reproduce the counts and the surviving quadratic extensions below 101. The count is a consequence of the conventional reduction theorems; it has no bearing on unresolved real metrics outside the covered families.
