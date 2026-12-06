"""Check congruence collision, prime support incidence and physical divergence in dependency order."""
import os
from pathlib import Path
import sys

import check_popular_circumcenters as checker


if __name__ == "__main__":
    os.environ["LEAN_PATH"] = str(Path.cwd()) + os.pathsep + os.environ.get("LEAN_PATH", "")
    checker.MODULES = [
        "finite/PrimePowerHeight",
        "finite/DiameterArc",
        "finite/HullDiameterIncidence",
        "finite/DiameterChart",
        "diameter/RefinedFiber",
        "diameter/DiameterCountBase",
        "diameter/EndpointChart",
        "diameter/DiameterCount",
        "lines/CollinearRare",
        "incidence/CongruenceDiameter",
        "finite/ImaginaryQuadraticInert",
        "finite/ImaginaryQuadraticPowers",
        "incidence/QuadraticLatticeHeight",
        "incidence/RarePrimeSupport"
    ]
    sys.exit(checker.main(Path(sys.argv[1]), Path(sys.argv[2])))
