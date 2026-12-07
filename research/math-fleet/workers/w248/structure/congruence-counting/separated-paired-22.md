# Disconnected paired terminal sets of 44 signed matrices

For every n≥4 the last signed comparison holds for every **fully paired** 44-element terminal whenever its 22 projective sites have at least two components under right distance ≤2. The mixed 44-element population is already covered by the independent signed theorem. The connected 22-site problem uses the separate size-43 branch computation.

At n≤1024 use the archived entire signed counts. At n≥1025 the projective short-word systole exceeds 42. A nontrivially folded component produces a chordless cycle whose occupied closed neighborhood has at least 65 projective positions by the long-cycle count in the mixed-terminal theorem. Thus it already pays 44, and the remaining configurations lift each component and its closed neighborhood to the integral marked graph. A paired terminal lies on the projected sphere of depth D, giving the necessary three-step inward exposure against all selected points.

The finite exposed-component profile shows that only 13+9,14+8,16+6,17+5 and 21+1 can have total closed right size below 44. The only possible total of 42 occurs for the 16+6 split; the two individual neighborhoods then have 30 and 12 sites. The exact seven individual-size cases, including both single-slack choices for this partition, appear in the verifier. All other partitions have already paid the comparison.

If the two closed neighborhoods total 43, every image of every source under each left mark must belong to the right union in a failing configuration. If the components have mutual distance ≥5, their closed neighborhoods are at distance ≥3. The left image of the larger component remains connected by steps of at most two and must therefore lie entirely in one of the two neighborhoods. Except for 13+9 and 14+8, its size exceeds the smaller right neighborhood outright. For those two cases all 16 and 56 integral shape/orientation pairs respectively were checked: none admits any translation of the larger shape into the smaller closed neighborhood. For each possible anchor image the test compares all remaining points modulo either sign, with entry gcd excluding any further modulus ≥1025. Hence both left marks would keep the large shape in its own right neighborhood, contradicting the previously verified through-42 single-component test (the large shape has at most 21 sites and strictly fewer than twice its size in its closed right neighborhood).

When the total is 42, failure permits at most **one** outside projective point across both left marks. At mutual distance ≥7 the two right neighborhoods have distance at least five. A connected left image with at most one outside point cannot reach both neighborhoods: a two-step chain crossing via only that one point could bridge a gap of at most four. The larger image has 16 sites, exceeding the smaller neighborhood's 12 plus one. It thus avoids the smaller neighborhood, and the two marks combined add at most one to its own 30. The previously checked 16-site bound requires at least 32. This also explains why the near test must include distances five and six in this case.

For nearer placements anchor the large shape A on the integral group. Every relative placement has the form g=a w b⁻¹ for selected a∈A, b∈B, and a right word w of distance 3..4, or 3..6 for the total 42 case. Both orientations of B are included. If at most t∈{0,1} extra sites are possible, at least one of any t+1 fixed large anchors must be sent into the right neighborhood. This gives a finite list of possible matrices for the normalized conjugates of each left mark. Trace congruences and exact-or-gcd point comparisons give a superset of all modular possibilities. No disjoint placement retains both required left moves, even before testing their mixed trace.

| Large sites and closed size | Small sites and closed size | Relative placements | Disjoint right neighborhoods | Admit both left marks |
|---|---|---:|---:|---:|
| 13 / 25 | 9 / 18 | 5,184 | 3,288 | 0 |
| 14 / 27 | 8 / 16 | 17,648 | 11,168 | 0 |
| 16 / 30 | 6 / 12 | 4,500 | 3,888 | 0 |
| 16 / 30 | 6 / 13 | 3,564 | 2,262 | 0 |
| 16 / 31 | 6 / 12 | 166,002 | 105,990 | 0 |
| 17 / 32 | 5 / 11 | 3,934 | 2,506 | 0 |
| 21 / 39 | 1 / 4 | 4,552 | 2,888 | 0 |

The largest trace magnitude among all screened anchors is 207, and every actually attempted negative point comparison already separated by the entry-height bound. The verifier retains the gcd fallback for exact modular coverage. Each traced left image lies in the union of the two final signed levels, with both lifts at a paired source; 44 projective neighbors consequently prove g_(D−1)≥44.
