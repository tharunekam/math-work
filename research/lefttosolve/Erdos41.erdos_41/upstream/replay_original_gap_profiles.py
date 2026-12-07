"""Select the original full-gap endpoints for the shared pinned FormalConjectures checker."""
from pathlib import Path
import sys

import replay_modern_endpoints

TARGETS = {
    "OriginalSignedForwardGapFibres": ["Erdos41.OriginalSignedForwardGapFibres.native", "Erdos41.OriginalSignedForwardGapFibres.corrected"],
    "OriginalTranslatedGapLedger": ["Erdos41.OriginalTranslatedGapLedger.translated"],
    "OriginalTranslatedForwardMovingDip": [
        "Erdos41.OriginalTranslatedForwardMovingDip.shifted",
        "Erdos41.OriginalTranslatedForwardMovingDip.family",
        "Erdos41.OriginalTranslatedForwardMovingDip.mixture",
        "Erdos41.OriginalTranslatedForwardMovingDip.alternative",
    ],
    "OriginalForwardMovingDip": ["Erdos41.OriginalForwardMovingDip.dip"],
    "OriginalCriticalGapProfileBatch": [
        "Erdos41.OriginalCriticalGapProfileBatch.zero_of_limit",
        "Erdos41.OriginalCriticalGapProfileBatch.zero_of_flat",
    ],
    "OriginalMovingConsecutiveGapProfiles": ["Erdos41.OriginalMovingConsecutiveGapProfiles.strips"],
    "OriginalGapProfileFlatnessInDensity": [
        "Erdos41.OriginalGapProfileFlatnessInDensity.counts",
        "Erdos41.OriginalGapProfileFlatnessInDensity.zero",
    ],
}

if __name__ == "__main__":
    replay_modern_endpoints.TARGETS = TARGETS
    for module in TARGETS:
        source = Path("research/lefttosolve/Erdos41.erdos_41") / (module + ".lean")
        sys.argv.extend(["--changed", str(source)])
    sys.exit(replay_modern_endpoints.main())
