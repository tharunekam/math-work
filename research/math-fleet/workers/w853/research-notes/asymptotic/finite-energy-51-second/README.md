# Four additional exact energies at order 51

For the A085807 matrix of order 51, this addition proves strict improvement over the natural permanent at squared displacement energies 54, 82, 86 and 88. Combined with the first packet this covers 54 of the 70 positive even energies below .054 times 51². That packet also covers all energies at or above the continuous threshold. The unfilled energies after this checkpoint are 56 through 80 by twos, 84, 92 and 94. This stage makes no assertion on those 16 shells.

At energies 82, 86 and 88 the three signed directional Gram bounds from the first packet give normalized lower bounds of 1.1934500, 1.1932699 and 1.1933025, respectively, in every variance interval. The natural normalized permanent is at most 1.193232823259. The individual rational comparison cells are listed in scalar-shells.json. The normal entry recomputes each cell and checks coverage and strictness before comparing its exact integer results.

For energy 54, condition the four-block quota law at the first three or four labels and choose the reference matrix from those fixed labels and the increasing completion. The two affine lower bounds and the repair of column sums are derived in conditional-quota.md. Each of 150 freely selected prefixes carries either a strict scalar inequality or two certified affine forms. derive-branch-rule.js reconstructs their exact coefficients from the prefix alone. The integral graph comprises all permutations at energy 54. A prefix rule applies only while the search remains below that very prefix. An integer dynamic program computes its minimum over the permitted suffix. All other comparisons are the 256 verified scalar, signed Gram and block-tangent directions from the first packet. This leaves 56,867 fully specified profiles after 723,491 nodes, 99 direct prefix cuts and 3,292 affine cuts. Each remaining profile passed the independently recalculated nonlinear fixed-law inequality using seed 12. The least lower log was 36,967 in units of 10⁻⁷. The uncompressed canonical stream, including its interval masks, has SHA-256 f04bbcf70c262da0abd8697e5d4b272e4f08dbd69de2e5de43449904edcb635b.

The dependency is the adjacent frozen finite-energy-51-first package and its audited finite-site geometry, including the lower-order proof tree 42a084f5ed0c9d27ce6e39e103fcbeb60887b080. The three new directional comparisons retain all the original calibrated input values. Supply --base to use a differently named checkout of that first packet. Python 3, Node.js and g++ with C++17 support are required.

    python3 replay.py --base ../finite-energy-51-first
    python3 replay.py --base ../finite-energy-51-first --part audit
    python3 replay.py --base ../finite-energy-51-first --part rules
    python3 replay.py --base ../finite-energy-51-first --part graph
    python3 replay.py --base ../finite-energy-51-first --part direct

The graph-only replay uses the stored rules and independently regenerates its numerical features, leaf stream, reference law and final log comparison. The rules replay checks the derivation of all 150 stored rules. The default runs both, the three direct shells, and the independent small-order subset-permanent audit.
