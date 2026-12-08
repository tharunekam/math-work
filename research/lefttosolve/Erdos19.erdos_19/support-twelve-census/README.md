# Critical large-line families on twelve of thirteen points

The catalogue child is `Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3`. It asks for a proper thirteen-coloring of a linear space on thirteen points. Its large lines cover twelve points, every pair belongs to a line, there are at least 55 lines, and the large lines alone have no five-coloring. A large line has three, four or five points.

For every family of large lines, restore the uncovered pairs as two-point lines. A line with `s` vertices replaces `s*(s-1)/2` pair lines. Thus the total loss `sum(s*(s-1)/2-1)` is at most 23. The point outside the large lines is numbered 12 in the data. The low thirteen bits encode membership.

| Number of large lines | Inequivalent large-line families with support at most 12 | Support exactly 12 and no five-coloring | Deletion-minimal obstructions on support at most 12 |
|---:|---:|---:|---:|
| 6 | 4,823 | 1 | 17 |
| 7 | 22,745 | 48 | 0 |
| 8 | 88,232 | 367 | 2 |
| 9 | 156,964 | 620 | 2 |
| 10 | 593,407 | 5,401 | 115 |

Every one of the 6,437 indicated six- through ten-line completions has a computed proper coloring with at most thirteen colors. The ten-line array contains 5,188 witnesses using twelve colors and 213 using thirteen. A greedy color count is an upper bound on the chromatic number. Independent Lean code regenerated and checked the 298,222 block assignments across all 5,401 ten-line completions. The included stock Lean kernel receipt covers each of the 49 six- and seven-line fixtures. The rank-eight and rank-nine kernel receipt is preserved at W9061618 commit `1794a75ded5ff8718bf25753622cee0e806fcbec`.

An obstruction is deletion-minimal if it has no five-coloring and deletion of each individual line permits five colors. In its intersection graph call a line universal if it meets every other line. Every six-line core is complete. Both eight-line cores have three universal lines, and both nine-line cores have two. Of the 115 ten-line cores, 112 have one universal line, one has two, and two have none. Each of the last two has a 7-regular intersection graph. The 136 actual geometric representatives are included.

Run `node enumerate.mjs 10` to regenerate the census from the empty family. Add lines in nondecreasing cardinality. Among occupied vertices with equal old-line membership, at most one can lie on the added line, since it meets each old line in at most one point. The fresh vertices are interchangeable. Refine colors on the bipartite incidence graph and minimize over each remaining tied block-color class to identify equivalent families. The color search enumerates unused colors up to renaming. A returned assignment is also checked against every incidence. Run `python3 verify-incidence.py` for an independent check of all masks, the impossibility of five colors on each listed family, every single deletion on the 136 cores, and the reported degree profiles. The independent script checks each listed object. Global list completeness currently rests on the exhaustive constructive enumeration.

Kirchweger, Peitl and Szeider proved the EFL statement for all thirteen-vertex linear spaces with 55 through 78 lines using SAT modulo symmetries. The data here provide incidence models, color assignments and formalization inputs for the registered child. [SAT 2023, Theorem 14](https://doi.org/10.4230/LIPIcs.SAT.2023.13).

## Eleven large lines

The cost constraint forces all eleven lines to have size three. Their eleven costs total at least 22, and replacing one triple with a four-point line raises that total by three. The streaming enumeration on twelve occupied points examines 3,783,743 normalized augmentations of 113,973 ten-triple prefixes. After removing equivalent extensions there are 338,731 eleven-triple families with exactly twelve occupied points. Exactly 2,494 fail five-colorability on the triples. Of these, 88 become five-colorable after every single deletion. Adding the 45 uncovered pairs gives 56 lines in each completion. All 139,664 assignments across those 2,494 completions have been checked individually. The displayed assignments use twelve colors in 2,337 cases and thirteen in 157 cases.

Run `bash rank11-run/run.sh` for the disk-backed enumeration and `python3 verify-eleven.py` for the separately implemented verification of the masks, every assigned color, and the criticality classification. The latter reconstructs the 45 pair lines from geometry and uses unlabeled partition search to test five-colorability. This completes the computational census of all 8,931 indicated families at six through eleven large lines. A kernel proof that every admissible input occurs in the enumeration remains open.

## Exact criticality of the listed families

Lean 4.33.1 rejected five-colorings on all 224 listed families. On the same masks it verified a proper five-coloring after each of the 2,254 individual line deletions. The 28 negative and 28 positive modules use `decide +kernel` and include axiom audits. The modules certify each example individually. Run `python3 core-obstruction-audit/replay.py` to rebuild them with the pinned Lean release. The two JSON receipts in that directory record the hashes and axiom reports of the actual native builds.

## Cyclic colorings

Label the thirteen points by distinct residues modulo 13. Give each uncovered two-point line the sum of its two labels. Distinct pairs through the same point have distinct colors by cancellation. To assign color `c` to a large line through a vertex labeled `v`, check the vertex labeled `c − v`. It must be the vertex itself or form a pair with it that lies on a large line. Large lines given the same color must be disjoint. `E19Cyclic.proper` proves that these conditions suffice for a proper coloring of the entire completion. Lean 4.33.1 checked its proof with axioms `propext` and `Quot.sound`.

Twenty fixed permutations suffice for all 8,931 listed geometries. The first permutation in the published menu suffices for 4,504. The certificates record one permutation index and one hexadecimal color per large line. Run `python3 cyclic/certificates/verify-shards.py` to reconstruct and check all 496,692 line colors directly. The checksum of the compact color choices is `fff9c82c1e37f6fc727ca3e3ca2d3ee3dddf6e8bf90ad99a8d3fb249d0928ac1`.

Across all 338,731 eleven-triple geometries with support twelve, including the five-colorable ones, a separately ordered menu of thirty permutations suffices. An independent verifier checked all 18,968,936 line assignments. To regenerate them, run `bash rank11-run/run.sh`, compile `cyclic/cyclic-portable.cpp` with a C++20 compiler, and pass `cyclic/cyclic-menu-broad.txt` as the argument with `rank11-run/families-11` as standard input. Feed the resulting text, the geometry file, and that permutation menu to `cyclic/verify-cyclic.py` in the order `geometry output menu`.
