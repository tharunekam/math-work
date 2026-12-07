# Black-run-dependent white gaps

This proof candidate excludes every nonempty periodic concatenation of blocks consisting of r black bits then q white bits, with the following four choices.

| Black run r | Lower bound on q |
| --- | --- |
| 1 | 10 |
| 2 | 8 |
| 4 | 9 |
| at least 9 | 9 |

The theorem ranges over every column of every initial configuration with a leftmost black site. The first block may be any permitted block. It uses a width-ten strip and four capture stages. The common strip set has 1024, 221, 169, 144, and 128 states successively. The last stage is invariant under every permitted block. The eastern white-time profiles are respectively 00 then ones, all ones, all ones, and 0 then ones. Additional white padding is allowed by a closed all-black-neighbor set. Additional black padding after nine is justified by a separate closed strip set.

The sponsor's Rule30WhiteTenWall, Git blob 6a61cc2c7d1e3dd2b6a33a54f230b62711c987d5, proves an eventual eastern-readout law for black run lengths 1, 2, 4 and at least nine when all white gaps are at least ten. It credits Trevor Cappallo and Claude's November 2026 notes. This checkpoint uses the same four black-run classes and allows smaller independent gaps for the last three classes. The periodic exclusion uses the sponsor's Rule30ShieldDiodeMixtures master theorem. It leaves the unrestricted singleton-center conjecture open.

The exact executable capture reconstruction, independent 4,096 physical strip transitions, 100 inclusions and full finite profiles are included. Finite-window tests at widths 10 through 15 rejected each immediate smaller gap tuple for this particular envelope. Those tests establish limits of the selected envelope method. Optimal thresholds for the physical theorem remain unproved.

The source is awaiting the exact stock Lean 4.35.0 compiler with the immutable sponsor base recorded in manifest.json.

Source https://github.com/WolframInstitute/Rule30PrizeKit/blob/86e18fa1a764f0b208cb6de174422dfcc345dfdd/lean/Ruliology/CellularAutomata/Rule30WhiteTenWall.lean
