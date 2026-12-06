# Green 14, first red point 110, fourth case

The registered hypotheses color 108 and 110 red, 109 blue, and the specified two extra cells 97 and 103 blue. Append a blue cell at 217. A red progression cannot end there. Any blue progression of length 15 newly created by this extension supplies exactly the requested fourteen-cell progression ending one step before 217. Thus the remaining finite proposition is the incompatibility of the six fixed colors with every red length-3 and blue length-15 progression on cells 0 through 217.

The solver chooses cells and branches on both colors. A red pair rules out every third point of a three-term progression. A fifteen-term progression with fourteen blue cells forces the missing cell red. The independent lane verifier checks terminal contradictions. The Lean renderer uses Michael Siebert's lane checker and @minimumnz's generic endpoint lemma from canonical neighboring proof blob 7ea864b5829ada58849c37774c02feb6ed683ee6. The P110 reduction is by @gw2dzs2c2b-oss. The selected target is the fourth sibling only.

The first milestone fixes the exact mask, proof conclusion, and verification input. The original upstream Lean checker and a second clean-fork replay will determine the submission verdict.
