"""Grade the coordinate-rank and one-rare theorems together with every local import."""
from pathlib import Path
import sys

import check_popular_circumcenters as checker


if __name__ == "__main__":
    checker.MODULES = [
        "finite/GeneratedSubfieldRank",
        "finite/CircumcenterChordDeterminant",
        "finite/CircumcenterFieldLinear",
        "finite/CircumcenterPeeling",
        "finite/PopularCenterBudget",
        "incidence/IncidenceBudget",
        "incidence/CircleIncidence",
        "lines/CollinearRare",
        "rings/SeparatedCircles",
        "rings/TwoRingGeometry",
        "incidence/PinnedIncidences",
        "incidence/PopularCircumcenters",
"""Grade the coordinate-rank and one-rare theorems together with every local import."""
from pathlib import Path
import sys

import check_popular_circumcenters as checker


if __name__ == "__main__":
    checker.MODULES = [
        "finite/GeneratedSubfieldRank",
        "finite/CircumcenterChordDeterminant",
        "finite/CircumcenterFieldLinear",
        "finite/CircumcenterPeeling",
        "finite/PopularCenterBudget",
        "incidence/IncidenceBudget",
        "incidence/CircleIncidence",
        "lines/CollinearRare",
        "rings/SeparatedCircles",
        "rings/TwoRingGeometry",
        "incidence/PinnedIncidences",
        "incidence/PopularCircumcenters",
        "incidence/CircumcenterReconstruction",
        "finite/PlanarGram",
        "incidence/CircumcenterField",
        "incidence/CircumcenterTranscendence",
        "incidence/SubfieldCenters",
        "incidence/DistanceFieldGenerators",
        "incidence/DistanceSpectrumDimension",
        "incidence/TwoAnchorAlgebraic",
        "incidence/DistanceAlgebraicDimension",
        "incidence/IndependentCoordinateBound",
        "finite/DiameterArc",
        "finite/HullDiameterIncidence",
        "finite/DiameterChart",
        "diameter/RefinedFiber",
        "diameter/DiameterCountBase",
        "diameter/EndpointChart",
        "diameter/DiameterCount",
        "incidence/DiameterDegree",
        "incidence/CircumcenterConcentration",
        "incidence/OneRareConcentration",
        "incidence/OneRareTranscendence",
    ]
    sys.exit(checker.main(Path(sys.argv[1]), Path(sys.argv[2])))        "incidence/CircumcenterReconstruction",
        "finite/PlanarGram",
        "incidence/CircumcenterField",
        "incidence/CircumcenterTranscendence",
        "incidence/SubfieldCenters",
        "incidence/DistanceFieldGenerators",
        "incidence/DistanceSpectrumDimension",
        "incidence/TwoAnchorAlgebraic",
        "incidence/DistanceAlgebraicDimension",
        "finite/DiameterArc",
        "finite/HullDiameterIncidence",
        "finite/DiameterChart",
        "diameter/RefinedFiber",
        "diameter/DiameterCountBase",
        "diameter/EndpointChart",
        "diameter/DiameterCount",
        "incidence/DiameterDegree",
        "incidence/CircumcenterConcentration",
        "incidence/OneRareConcentration",
        "incidence/OneRareTranscendence",
    ]
    sys.exit(checker.main(Path(sys.argv[1]), Path(sys.argv[2])))
