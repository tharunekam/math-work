# Asymmetric exchanges near two odd-primary tetrahedron families

For each of the two explicit 35-tetrahedron seeds (F) below, let (D) range over subsets of (F) of size one or two and (A) over subsets of the 91 other tetrahedra of size zero, one or two. Every acyclic three-dimensional simplicial complex on these nine vertices whose tetrahedra are ((F − D) ∪ A) has an integral acyclic completion with the entire two-skeleton. Exchanges are labeled and can destroy every symmetry. The two searches together examine 5,275,620 seed/family pairs. This result leaves arbitrary nine-vertex complexes and the full root open.

Tetrahedron IDs start at zero in lexicographic order on four-element subsets of `0..8`. In the orbit ordering of `asymmetric-primary.js`, the first seed is the union given by mask 57728 for the cycle on `0..6` and the second by mask 38196 for the cycle on `0..4`. The script emits both physical seed lists. In each search there are 630 choices of deletion and 4,187 of addition.

| Test outcome | Seven-cycle seed | Five-cycle seed |
|---|---:|---:|
| Too many forced triangles for integral acyclicity | 2,522,632 | 973,005 |
| Dependent tetrahedron boundaries modulo 2 | 49,203 | 372,180 |
| Other forced two-dimensional homology modulo 2 | 0 | 1,215,555 |
| Triangular integral completion | 64,638 | 66,395 |
| Dependent tetrahedron boundaries modulo 3 | 133 | 9,245 |
| Dependent tetrahedron boundaries modulo 5 | 0 | 1,390 |
| Other unit determinant completion | 1,204 | 40 |
| **Total** | **2,637,810** | **2,637,810** |

A dependent top-boundary family over a prime cannot belong to an integral-acyclic three-complex by the universal coefficient theorem. If the triangle support has a space of two-cycles of dimension exceeding the number of tetrahedra, some two-cycle cannot be filled even if every forced tetrahedron is used. Adding further lower-dimensional faces cannot remove any such cycle. In the full two-skeleton, project two-cycles to triangle coordinates away from a chosen apex. The resulting 56 coordinates are an integral lattice basis because each coordinate is represented by the boundary of its apex tetrahedron. A unit square minor on the forced tetrahedra extends to a full unit determinant by adjoining apex tetrahedra for the unused rows. Distinctness follows because an already forced apex column has zero entries outside its own row, so its own row must have been selected in the unit minor. The uniform proof of the lifting to a simplicial completion is in `PROOF.md`.

The raw independent replay builds full signed-incidence supports, computes mod-2 rank by separate low-pivot elimination on raw boundaries, and tries singleton rows for each of the nine apexes. It revisits every input and compares the identities of all 12,012 remaining families. The signed search uses fraction-free integer elimination. Its independent verifier checks every modular dependence on the full 84-row signed boundary, and every proposed unit determinant modulo the three distinct primes 65521, 65519, 65497. A selected minor of order at most 36 has absolute determinant at most 2^36 by the column norm bound. The prime product is greater than twice that bound. Three consistent residues of +1 or three of −1 give the exact signed determinant. Both independent passes finished with 12,012 signed certificates checked, 1,244 of them unit minors. Across both searches there were 132,277 positive integral completions and 5,143,343 homological obstructions.

Run with Node.js from this directory.

```sh
node asymmetric-primary.js > asymmetric-inputs.json
node asymmetric-signed.js asymmetric-inputs.json
node asymmetric-verify.js asymmetric-inputs.json
```

The independent full-family replay gives `{count:2637810,units:64638,excluded:2571835,remaining:1337}` and `{count:2637810,units:66395,excluded:2560740,remaining:10675}`. The verifier source is pinned at `47510400d3ab76b9284a7fb856ae0732e11fffda`. The source and replay are finite exact computations. They do not furnish a Lean proof of the unrestricted target.
