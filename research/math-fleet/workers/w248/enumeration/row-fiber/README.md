# Exact signed sphere spectra from primitive first rows

The independent first-row traversal below reconstructs every coefficient and every terminal matrix in the registered sign-sensitive Cayley graph of SL₂(ℤ/n) at the 34 levels recorded in row-fiber-benchmarks.json. They include five levels beyond the previous large-level list. No rank falls and subsequently rises in any of these records. At n=1785 this is the complete original order **4,737,761,280**, with terminal matrices 239I and −239I and predecessor count 10. Since 239²≡1 mod 1785, these are genuine central units. The proof of full unimodality at arbitrary modulus remains open.

| n | Group order | First mode | Mode count | Diameter | Last two signed counts |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1025 | 1,033,200,000 | 38 | 173,868,934 | 51 | 10, 2 |
| 1031 | 1,095,911,760 | 39 | 185,613,176 | 49 | 172, 6 |
| 1035 | 944,317,440 | 38 | 160,268,052 | 51 | 24, 2 |
| 1071 | 1,065,996,288 | 39 | 178,946,908 | 51 | 24, 2 |
| 1785 | 4,737,761,280 | 42 | 805,519,388 | 55 | 10, 2 |

## A regular cyclic covering in the original right marks

For a primitive first row (a,b), choose one second row (c,d) with ad−bc=1 modulo n by Bézout. All possible second rows are (c,d)+t(a,b), t∈ℤ/n. For a proposed second row (x,y) of determinant one, its unique phase is t=dx−cy. Indeed (ad−bc)x=a(dx−cy)+c(ay−bx) and (ad−bc)y=b(dx−cy)+d(ay−bx). Thus this parametrization also works when neither a nor b is a unit.

Every right mark multiplies both rows by the same matrix, so it moves a whole primitive-row fiber to another fiber by adding a fixed phase offset. This is the reason the code groups by first **row**. It can apply all three projective marks using whole machine words in all three directions. The earlier independent wide_signed_layers.cpp groups by first column and uses individual rotation updates. Both reconstruct the same signed metric.

Projective sign and conjugation by diag(1,−1) preserve the marked distance from the identity. Together they allow the canonical first row min(±a),min(±b), where each minimum uses residues 0,…,n−1. If the row is changed by signs (u,v) its lower row changes by (v,u), so the phase acquires a sign uv as well as an offset. The program handles reverse phase reads by fixed-width bit reversal. A generic row has projective multiplicity two; a row with a coordinate fixed by negation has multiplicity one. In this latter case all n phases are kept, including any symmetry inside that single row. The exact weighted state count is checked against n³∏_{p|n}(1−p⁻²)/2.

Starting with the identity, form successive full projective balls. For every stored row the next phase bitset is the union of its current bitset and the rotated or reflected bitsets of its three neighbors. Two alternating buffers suffice. Partial final words are masked and cyclically padded, retaining all n phases at powers of two and across word boundaries. Word population counts give the complete projective histogram and detect when the whole group has been reached. The bitset operations are deterministic and involve no floating-point comparisons.

For each k the separate recorded projective distances to Tᵏ and STᵏ convert the quotient counts to the actual signed counts. The positive translation costs d_Q(Tᵏ) and its negative costs 1+d_Q(STᵏ), as proved previously for the registered signed word relation. Other projective positions have two equal-distance lifts (a shortest word uses a rotation whose sign may be reversed). Finally reconstruct the actual matrices, include each physical sign at its appropriate distance, and verify inversion, reflection, determinant one and terminal cardinality.

## Independent checks and reproducibility

The new implementation and a separate unreflected version agreed on every coefficient in both graphs, all 2n translation-depth entries and every labeled terminal matrix at 25 boundary and composite test moduli. The independent archived signed census matched at each tested n≤1024. At 1105 and 1189 the previously recorded full signed **and** projective spectra also agree coefficient by coefficient. verify_row_fibers.py reconstructs the full four-generator matrix graph directly for benchmark levels ≤20, expands it by exact breadth-first search, and checks the labeled terminal set separately.

row-fiber-benchmarks.json is a gzip/base64 envelope. It contains all signed/projective coefficients, both translation-distance arrays and all physical terminal matrix entries, with an independent SHA-256 for the decompressed JSONL. Exact wall time is omitted from the deterministic archive. The 34 group orders sum to 14,887,889,232. Compile with `g++ -O3 -std=c++17 -fopenmp row_fiber_spheres.cpp -o row_fiber` and give the desired moduli as integer arguments. The native process returns 2 after writing a nonunimodal full profile, if found. Run `python3 verify_row_fibers.py row-fiber-benchmarks.json` from this directory to verify the archived rows against the independent evidence. The hosted job also computes full spectra at the new mixed and squareful levels listed in its matrix; its inclusion here is not a claim about those pending outcomes.
