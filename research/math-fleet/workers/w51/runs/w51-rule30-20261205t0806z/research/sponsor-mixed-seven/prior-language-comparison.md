# Mixed-seven comparison with the published tail language

The length-21 calibration word is `011111111111000000010`. Its rotations starting at positions 1, 2 and 3 have nine initial black bits and pass the published width-five tail automaton. The existing stock-kernel proof of this example provides a calibration of the general mixed-seven argument. The earlier width-five theorem supplies its prior coverage.

The primitive length-29 word is `01111111011111111111000000010`, formed by dark7, dark7 and light7. Its only rotations with nine initial black bits start at positions 9, 10 and 11. The published automaton rejects their tails at zero-based tail positions 19, 18 and 17, respectively. An independent scalar width-five calculation produces the same failures.

The scalar width-six calculation starts with all 64 strip states and includes both possible outside bits at every step. Reading the word twice reaches ten states inside the twenty-state invariant used by the mixed-seven proof. Reading one word from that invariant returns inside it, and every white center tick has a single right-neighbor value. These finite calculations are recorded in `comparison.json`.

The four comparison declarations await the pinned Lean compiler. The general mixed-seven exclusion also awaits its original clean checker result. The canonical singleton-center claim has status OPEN.

The width-five language and its minimized automaton are contributed by Katip Kurtuluş and the collaborators credited in the sponsor module. The comparison uses its exact source at commit `86e18fa1a764f0b208cb6de174422dfcc345dfdd`. [Rule30LongRunTails](https://github.com/WolframInstitute/Rule30PrizeKit/blob/86e18fa1a764f0b208cb6de174422dfcc345dfdd/lean/Ruliology/CellularAutomata/Rule30LongRunTails.lean)
