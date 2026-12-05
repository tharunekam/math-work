"""Compile the triple-witness packing and its geometric application on the canonical plane."""
from pathlib import Path
import sys

import check_popular_circumcenters as checker


if __name__ == "__main__":
    checker.MODULES = [
        "finite/CircumcenterFieldLinear",
        "finite/PlanarGram",
        "finite/CircumcenterPeeling",
        "incidence/IncidenceBudget",
        "incidence/CircleIncidence",
        "lines/CollinearRare",
        "rings/SeparatedCircles",
        "rings/TwoRingGeometry",
        "finite/PopularCenterBudget",
        "incidence/PinnedIncidences",
        "incidence/PopularCircumcenters",
        "incidence/CircumcenterReconstruction",
        "incidence/CircumcenterField",
    ]
    sys.exit(checker.main(Path(sys.argv[1]), Path(sys.argv[2])))
