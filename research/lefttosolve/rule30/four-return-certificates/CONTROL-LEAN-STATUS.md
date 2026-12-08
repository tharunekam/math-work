# Exact controlled Rule 30 maps at every finite width

Choose a strip of $w$ cells in left-moving coordinates. At each tick the two cells immediately west of the strip may be prescribed. A program is one pair of binary boundary signals, common to every initial state of the strip. Write $Q_s$ for $s$ ticks under the all-false western boundary.

For every $r\leq w\leq 2\cdot2^r$, a finite $N$ exists such that for all $n\geq N$ and $0\leq s<2^r$, the maps reachable at exactly $2^rn+s$ ticks are precisely $Q_s\circ g$, where $g$ ranges over the legal triangular maps. The threshold is uniform over the desired map and the residual phase. One may take $r=w$ at every width, including width zero. [All-width statement and proof](ControlledStripAllWidths.lean)

## Coefficients and the exact number of maps

At each new cell, the output is its own input XOR a Boolean polynomial of the cells to its west. Write a squarefree monomial's support as a binary word in decreasing variable order. The empty word, a single bit, and every word starting with zero are permitted. A word starting with 11 is forbidden, and a word starting with 10 is permitted precisely when its remaining suffix is permitted. Every permitted coefficient at each site can be prescribed independently. Two coefficient assignments give the same physical map exactly when they agree on all permitted positions within the strip. [Faithful coefficient chart](LegalCoefficientCharts.lean)

Let $D_w$ be the total number of permitted coefficients on a width-$w$ strip. The kernel constructs a list of exactly $2^{D_w}$ maps for each residual phase, proves it has no duplicates, and proves its members are exactly the physically attainable maps at every sufficiently late time with that phase. The closed formulas are
$$3D_{2j}+2=2\cdot4^j+3j,\qquad 3D_{2j+1}+1=4^{j+1}+3j.$$
The first seven positive widths have $D_w=1,3,6,12,23,45,88$. At width one both maps occur in one tick. At width two all eight triangular maps occur in exactly two ticks, and the identity cannot occur in one tick. [Exact enumeration](ControlledStripExactCount.lean) · [Closed formulas](LegalMaskCount.lean) · [Small widths](ExactWidthTwo.lean)

## Proof

The physical derivative identities exclude every forbidden monomial at normalized time. Legal shears compose, and their actions on finite strip states are faithful. Recursively differentiating the truth table recovers each coefficient. These steps give necessity and identify the concrete permutation group that must be reached. [Physical necessity](DrivenMapNormal.lean) · [Coefficient recovery](LegalCoefficientFreedom.lean)

The proof orders the constraints fixing the action one western prefix at a time. Once all shorter states are fixed, the flip of the next cell at any prescribed shorter state is a homomorphism to the binary group. Intersecting these kernels produces a finite sequence ending at the identity. Given a proper subgroup, the proof constructs a nontrivial binary character vanishing on it. The index-two induction extends an invariant character from the kernel. The physical spanning theorem detects all these characters, including the character recording the parity of the number of blocks. [Binary detection theorem](BinaryTowerDetection.lean) · [Triangular stabilizers](BinaryStabilizerTower.lean) · [Signed physical generation](PurePhysicalGeneration.lean)

Positive programs form a subgroup because a strip permutation has dyadic period and its inverse can be implemented by an odd number of repetitions. Signed generation supplies an odd-length identity program. Combining it with the constant-boundary dyadic idle program attains every sufficiently late normalized length. A fixed quiet permutation then gives the residual-time coset. [Positive programs](PositivePhysicalPrograms.lean) · [Exact clock padding](PhysicalClockPrograms.lean) · [Residual phases](PhysicalTimeCosets.lean)

## Verification

The release was Lean 4.33.1 at compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. All 49 named source files were read back at research commit `8365654dc1882a35a1598cb7d3655f9247817c12`. Their Git blob hashes and independent SHA-256 digests are in the [source manifest](native-control-4.33.1/complete-source-manifest.json). The fresh full replay starts with an empty proof-object directory and checks 143 printed axiom reports, allowing only `propext`, `Classical.choice` and `Quot.sound`. The replay uses Lean's core library. [Fresh full replay](native-control-4.33.1/clean-8365654d.txt) · [Replay driver](replay_control.py)

A second stock invocation compiled the nine concluding generation modules as one source and audited 20 declarations. Its receipt binds SHA-256 `42b5a2c55a30e4e7b3b043d58e48a0e6f3ceb99e68ad1c6fdabbd0af82e34c82`. [Combined source and receipt](all-width-kernel)

The boundary here is freely controlled. The density of black cells in the center column of the autonomous singleton remains open.
