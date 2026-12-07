# Original signed terminal comparison through 75

For each n ≥ 4, write D for the diameter and a(r) for the number of matrices at radius r in the original graph on SL(2,Z/nZ). If a(D) ≤ 75, then a(D−1) ≥ a(D). This adds the fully paired case a(D)=74 to the result through 73. A fully paired sphere has even size. The separate mixed-terminal comparison covers every mixed terminal of size at most 80.

In a putative failure at n ≥ 1341 there are 37 reflected terminal sites, and the union of their required right neighbors and left marks has size at most 73. A folded component would already require at least 75 positions since the nontrivial principal systole is at least 50. The integral dissection therefore applies. The full native finite verification through 1350 covers the remaining levels.

The connected case uses the odd reflection axis. At right costs 66, 68, 70 and 72 respectively there are 4, 3,025, 300,476 and 11,613,164 parameter choices. In the same order, 0, 108, 17,026 and 934,850 are exposed, and zero meet both original marks. The singular placement test and one-hole slack are incorporated in the connected certificate.

The deficient partition census has 166 entries. Refining it by exact component costs and reflection action produces 173 disconnected rows, divided into 78 pairs, 92 triples and three quadruples. The unequal component orders in every pair rule out exchanging the two. The 78 fixed orientations have 150,580,426 disjoint near placements and 156,074 remote shape pairs. No near placement admits the required left rotation, and every remote pair fails at least one marked test. The final nine pair rows are recorded in `checked-terminal-pairs-37-18-27.json`.

The three-component elimination requires only the two-component populations 26, 31, 32, 33, 34, 35 and 36. The case 36 was settled at 3a51f96af5becb2860a45b4687ae105af626861c before applying this implication. The three four-component rows are covered by the fixed-cycle, near-placement and remote-mark tests in `four-components-36-37.md`. No larger number of components occurs in the refined spectrum.

Run `node verify-terminal-36-37.cjs 37` for the combined ledger and `node verify-terminal-36-37.cjs 37 --replay` to regenerate the placements and component calculations. The theorem concerns the last adjacent pair of spheres under its stated size condition.
