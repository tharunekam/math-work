# Critical large-line families on twelve of thirteen points

The catalogue child is `Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3`. It asks for a proper thirteen-coloring of a linear space on thirteen points. Its large lines cover twelve points, every pair belongs to a line, there are at least 55 lines, and the large lines alone have no five-coloring. A large line has three, four or five points.

For every family of large lines, restore the uncovered pairs as two-point lines. A line with (s) vertices replaces `s*(s-1)/2` pair lines. Thus the total loss `sum(s*(s-1)/2-1)` is at most 23. The point outside the large lines is numbered 12 in the data. The low thirteen bits encode membership.

| Number of large lines | Inequivalent large-line families with support at most 12 | Support exactly 12 and no five-coloring | Deletion-minimal obstructions on support at most 12 |
|---:|---:|---:|---:|
| 6 | 4,823 | 1 | 17 |
| 7 | 22,745 | 48 | 0 |
| 8 | 88,232 | 367 | 2 |
| 9 | 156,964 | 620 | 2 |
| 10 | 593,407 | 5,401 | 115 |

Every one of the 6,437 indicated completions has a computed proper coloring with at most thirteen colors. The ten-line array contains 5,188 witnesses using twelve colors and 213 using thirteen. A greedy color count is an upper bound on the chromatic number. Independent Lean code regenerated and checked the 298,222 block assignments across all 5,401 ten-line completions. The included stock Lean kernel receipt covers each of the 49 six- and seven-line fixtures. The rank-eight and rank-nine kernel receipt is preserved at W9061618 commit `1794a75ded5ff8718bf25753622cee0e806fcbec`.

An obstruction is deletion-minimal if it has no five-coloring and deletion of each individual line permits five colors. In its intersection graph call a line universal if it meets every other line. Every six-line core is complete. Both eight-line cores have three universal lines, and both nine-line cores have two. Of the 115 ten-line cores, 112 have one universal line, one has two, and two have none. Each of the last two has a 7-regular intersection graph. The 136 actual geometric representatives are included.

Run `node enumerate.mjs 10` to regenerate the census from the empty family. Add lines in nondecreasing cardinality. Among occupied vertices with equal old-line membership, at most one can lie on the added line, since it meets each old line in at most one point. The fresh vertices are interchangeable. Refine colors on the bipartite incidence graph and minimize over each remaining tied block-color class to identify equivalent families. The color search enumerates unused colors up to renaming. A returned assignment is also checked against every incidence. Run `python3 verify-incidence.py` for an independent check of all masks, the impossibility of five colors on each listed family, every single deletion on the 136 cores, and the reported degree profiles. The independent script checks each listed object. Global list completeness currently rests on the exhaustive constructive enumeration.

Kirchweger, Peitl and Szeider proved the EFL statement for all thirteen-vertex linear spaces with 55 through 78 lines using SAT modulo symmetries. The data here provide incidence models, color assignments and formalization inputs for the registered child. Eleven-line completions are being verified separately. [SAT 2023, Theorem 14](https://doi.org/10.4230/LIPIcs.SAT.2023.13).
