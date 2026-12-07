"""Check signed global-difference slices and the finite dictionary obstruction against the original predicate."""
from pathlib import Path
import sys

import replay_modern_endpoints

ROOTS = {
    "OriginalSignedFullGapLedger.lean": ["native_slice", "nonnative", "ledger"],
    "upstream/GapDictionaryUpstream.lean": ["finite", "zero"],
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
