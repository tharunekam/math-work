"""Check the native sumset characterization and reflected-pair zero criterion against the original predicate."""
from pathlib import Path
import sys

import replay_modern_endpoints

ROOTS = {
    "OriginalSchurSpread.lean": ["budget","zero"],
    "PositivePrefixSchurCells.lean": ["translate","cell_card","original","prefix_count"],
    "OriginalFullSchurCellCounts.lean": ["actual"],
    "OriginalFullSchurCellPalette.lean": ["joint"],
    "ScrambledMomentExponents.lean": ["five","seven","counts","first_collisions"],
    "OriginalDenseCentreGame.lean": ["round"],
    "OriginalDenseWindowMultiplicity.lean": ["blocks"],
    "OriginalSchurCellPacking.lean": ["budget"],
    "OriginalSchurScaleBudget.lean": ["multiscale","actual"],
    "OriginalSchurOccupancyLayers.lean": ["all_levels"],
    "UpperHalfSchurExtremal.lean": ["size","target","attains"],
    "SchurReflectionDefect.lean": ["identity"],
    "OriginalCnfDigitLimit.lean": ["finite","eventually_below","tendsto","zero"],
    "CnfPolynomialDecay.lean": ["eventually_below","zero"],
    "SidonMatchingBudget.lean": ["third"],
    "OriginalDigitExteriors.lean": ["one","strings"],
    "PairObservationLoss.lean": ["read_pair","possible_length","cover","budget"],
    "OriginalPairObservationLoss.lean": ["budget"],
    "CensoredPairRecords.lean": ["disjoint_bottom","cutoff","early"],
    "UnmarkedPairPeak.lean": ["upper","lower","exact_count","first_overlap","positive_count"],
    "OriginalUnmarkedPairPeak.lean": ["count","liminf"],
    "JointNativeGapSum.lean": [
        "slice_of_unique",
        "mixed",
        "iff_slice"
    ],
    "DisjointPairTranslations.lean": [
        "separate",
        "recover",
        "packing"
    ],
    "DisjointPairPrice.lean": [
        "small"
    ],
    "OriginalJointNativeGapSum.lean": [
        "iff_slice",
        "mixed"
    ],
    "OriginalDisjointPairWidth.lean": [
        "finite",
        "zero"
    ]
}

if __name__ == "__main__":
    base = Path("research/lefttosolve/Erdos41.erdos_41")
    replay_modern_endpoints.TARGETS = {
        Path(file).stem: [f"Erdos41.{Path(file).stem}.{name}" for name in theorems]
        for file, theorems in ROOTS.items()
    }
    for file in ROOTS:
        sys.argv.extend(["--changed", str(base / file)])
    sys.exit(replay_modern_endpoints.main())
