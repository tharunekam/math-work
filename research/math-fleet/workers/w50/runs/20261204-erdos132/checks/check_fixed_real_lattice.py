"""Check the inert norm, prime-product bound and physical divergence in dependency order."""
import os
from pathlib import Path
import sys

import check_popular_circumcenters as checker


if __name__ == "__main__":
    os.environ["LEAN_PATH"] = str(Path.cwd()) + os.pathsep + os.environ.get("LEAN_PATH", "")
    checker.MODULES = [
        "incidence/GaussianDyadic",
        "incidence/IrrationalAspect",
        "incidence/AffineGramTransfer",
        "finite/PlanarGram",
        "incidence/BichromaticFiber",
        "incidence/BichromaticDiameter",
        "lines/CollinearRare",
        "incidence/DyadicRare",
        "incidence/GaussianLatticeRare",
        "incidence/AffineLatticeRare",
        "incidence/AffineShapeRare",
        "finite/PrimePowerHeight",
        "finite/DiameterArc",
        "finite/HullDiameterIncidence",
        "finite/DiameterChart",
        "diameter/RefinedFiber",
        "diameter/DiameterCountBase",
        "diameter/EndpointChart",
        "diameter/DiameterCount",
        "incidence/CongruenceDiameter",
        "finite/ImaginaryQuadraticInert",
        "finite/ImaginaryQuadraticPowers",
        "incidence/QuadraticLatticeHeight",
        "incidence/FixedRealLatticeHeight"
    ]
    sys.exit(checker.main(Path(sys.argv[1]), Path(sys.argv[2])))
