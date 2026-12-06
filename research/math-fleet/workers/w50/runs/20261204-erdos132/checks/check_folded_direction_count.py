"""Check the inert norm, prime-product bound and physical divergence in dependency order."""
import os
from pathlib import Path
import sys

import check_popular_circumcenters as checker


if __name__ == "__main__":
    os.environ["LEAN_PATH"] = str(Path.cwd()) + os.pathsep + os.environ.get("LEAN_PATH", "")
    checker.MODULES = [
        "finite/LatticeDirections",
        "finite/FoldedVector",
        "incidence/DirectionIncidence",
        "incidence/DirectionCardinality",
        "finite/LatticeDirectionFold",
        "finite/LatticeDirectionCardinality",
        "lines/CollinearRare",
        "incidence/LongestFoldedSlope",
        "incidence/ReflectedDirectionBound",
        "finite/PlanarGram",
        "incidence/GaussianDyadic",
        "incidence/IrrationalAspect",
        "incidence/AffineGramTransfer",
        "incidence/AffineDirectionCount"
    ]
    sys.exit(checker.main(Path(sys.argv[1]), Path(sys.argv[2])))
