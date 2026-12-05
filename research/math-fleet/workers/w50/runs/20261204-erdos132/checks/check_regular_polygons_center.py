"""Extend the pinned polygon checker with the independent insertion lemma and center endpoint."""
from pathlib import Path
import sys
import check_regular_polygons as base

base.MODULES.insert(base.MODULES.index("rings/TwoRingGeometry") + 1, "rings/PinInsertion")
base.MODULES.extend(["rings/TwoRegularPolygonsCenter", "rings/TwoRegularPolygonsCenterIsolated"])
if __name__ == "__main__":
    sys.exit(base.main(Path(sys.argv[1]), Path(sys.argv[2])))
