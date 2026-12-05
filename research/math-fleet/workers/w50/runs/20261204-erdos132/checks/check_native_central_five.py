"""Compile the 96-module sharp threshold from the raw upstream statements and pinned W50 files."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
root = Path(os.environ["GITHUB_WORKSPACE"])
base = Path("research/math-fleet/workers/w50/runs/20261204-erdos132/")
env = os.environ.copy()
env["LEAN_PATH"] = str(Path.cwd()) + os.pathsep + env.get("LEAN_PATH", "")
sources = [
  [
    "odd",
    "symmetry/AntipodalHull"
  ],
  [
    "odd",
    "symmetry/AntipodalVertex"
  ],
  [
    "odd",
    "symmetry/AntipodalDeletion"
  ],
  [
    "evidence",
    "finite/PlanarGram"
  ],
  [
    "evidence",
    "lines/CollinearRare"
  ],
  [
    "evidence",
    "finite/FrequencyBudget"
  ],
  [
    "evidence",
    "finite/SaturatedEven"
  ],
  [
    "evidence",
    "symmetry/AntipodalRadii"
  ],
  [
    "repairs",
    "symmetry/AntipodalGeometry"
  ],
  [
    "evidence",
    "incidence/CentralAntipodalParity"
  ],
  [
    "repairs",
    "symmetry/CentralSaturation"
  ],
  [
    "evidence",
    "incidence/RareIsometry"
  ],
  [
    "evidence",
    "symmetry/CentralAbout"
  ],
  [
    "odd",
    "symmetry/OddConvexErase"
  ],
  [
    "odd",
    "symmetry/OddCentralConvex"
  ],
  [
    "canonical",
    "CanonicalAltman"
  ],
  [
    "canonical",
    "CanonicalRigidity"
  ],
  [
    "odd",
    "symmetry/OddCentralTwoOutside"
  ],
  [
    "repairs",
    "symmetry/TwoOutside"
  ],
  [
    "evidence",
    "symmetry/CentralTwoOutside"
  ],
  [
    "odd",
    "symmetry/CentralNearConvex"
  ],
  [
    "finite",
    "incidence/IncidenceBudget"
  ],
  [
    "finite",
    "incidence/CircleIncidence"
  ],
  [
    "finite",
    "finite/DiameterArc"
  ],
  [
    "finite",
    "finite/HullDiameterIncidence"
  ],
  [
    "finite",
    "finite/GramConnector"
  ],
  [
    "finite",
    "finite/FiveColors"
  ],
  [
    "finite",
    "finite/Bridge"
  ],
  [
    "finite",
    "finite/FiveObstruction"
  ],
  [
    "finite",
    "finite/FiveMain"
  ],
  [
    "finite",
    "finite/DiameterChart"
  ],
  [
    "finite",
    "finite/FiveCycle"
  ],
  [
    "finite",
    "six/Geometry"
  ],
  [
    "finite",
    "six/SixFrequency"
  ],
  [
    "finite",
    "six/CycleOnSet"
  ],
  [
    "finite",
    "six/SixMain"
  ],
  [
    "finite",
    "diameter/EndpointChart"
  ],
  [
    "finite",
    "diameter/EndpointEdges"
  ],
  [
    "finite",
    "diameter/RefinedFiber"
  ],
  [
    "finite",
    "diameter/DiameterCountBase"
  ],
  [
    "finite",
    "diameter/DiameterCount"
  ],
  [
    "finite",
    "diameter/AllDiameter"
  ],
  [
    "finite",
    "seven/AnchorRatios"
  ],
  [
    "finite",
    "seven/AnchorGram"
  ],
  [
    "finite",
    "seven/SquareExtension"
  ],
  [
    "finite",
    "seven/SquareDirections"
  ],
  [
    "finite",
    "seven/SquareArms"
  ],
  [
    "finite",
    "seven/TwoPattern"
  ],
  [
    "finite",
    "seven/ReindexSquare"
  ],
  [
    "finite",
    "seven/SquareChart"
  ],
  [
    "finite",
    "seven/ScaledSquare"
  ],
  [
    "finite",
    "seven/ThreePattern"
  ],
  [
    "finite",
    "seven/QuadraticShapes"
  ],
  [
    "finite",
    "seven/QuadraticMasks"
  ],
  [
    "finite",
    "seven/RemainingAnchors"
  ],
  [
    "finite",
    "seven/CenteredTriangleCode"
  ],
  [
    "finite",
    "seven/CenteredMoments"
  ],
  [
    "finite",
    "seven/ScaledMoments"
  ],
  [
    "finite",
    "seven/TwoTripleBudget"
  ],
  [
    "finite",
    "seven/CenteredTripleBound"
  ],
  [
    "finite",
    "seven/RhombusCode"
  ],
  [
    "finite",
    "seven/IrrationalCertificateCore"
  ],
  [
    "finite",
    "seven/IrrationalAdjacent"
  ],
  [
    "finite",
    "seven/IrrationalComplement"
  ],
  [
    "finite",
    "seven/IrrationalGolden"
  ],
  [
    "finite",
    "seven/GoldenNonfree"
  ],
  [
    "finite",
    "seven/IrrationalPairObstructions"
  ],
  [
    "finite",
    "seven/IrrationalCodeTables"
  ],
  [
    "finite",
    "seven/IrrationalChartTriples"
  ],
  [
    "finite",
    "seven/IrrationalGeometry"
  ],
  [
    "finite",
    "seven/ScaledIrrational"
  ],
  [
    "finite",
    "seven/ThreeReindex"
  ],
  [
    "finite",
    "seven/IndependentFour"
  ],
  [
    "finite",
    "seven/EquilateralMatching"
  ],
  [
    "finite",
    "seven/SevenEdgeBridge"
  ],
  [
    "finite",
    "seven/SevenFrequency"
  ],
  [
    "finite",
    "seven/RhombusGeometry"
  ],
  [
    "finite",
    "seven/SevenMain"
  ],
  [
    "finite",
    "seven/EightAnchors"
  ],
  [
    "finite",
    "seven/DiameterSeparation"
  ],
  [
    "finite",
    "seven/EightDiameterSplit"
  ],
  [
    "finite",
    "seven/EightThreeDistances"
  ],
  [
    "finite",
    "seven/DistanceRows"
  ],
  [
    "finite",
    "seven/CircleMultiplicity"
  ],
  [
    "finite",
    "seven/SixRamsey"
  ],
  [
    "finite",
    "seven/SixRamseyComplement"
  ],
  [
    "finite",
    "seven/SevenIsolatedAnchors"
  ],
  [
    "finite",
    "eight/SevenSpanningRows"
  ],
  [
    "finite",
    "eight/SevenCenteredTwelve"
  ],
  [
    "finite",
    "eight/SevenAnchorTwelve"
  ],
  [
    "finite",
    "eight/SevenCircleOrTwelve"
  ],
  [
    "finite",
    "eight/EightEndpointDeletions"
  ],
  [
    "finite",
    "eight/EightMain"
  ],
  [
    "finite",
    "eight/SmallCardinalities"
  ],
  [
    "odd",
    "symmetry/FourSiteSharpness"
  ],
  [
    "odd",
    "symmetry/CentralNearConvexFive"
  ]
]
canonical = {
    "CanonicalAltman": ("erdos-132.R1.H1.R1.H1", "99247001612d66bd9b5ffd66090f1f4e8cea38e8", "canonicalAltman"),
    "CanonicalRigidity": ("erdos-132.R1.H1.R1.H3", "f8098743077b7d29be36e7c1849d5346c70a351a", "canonicalRigidity"),
}
def kernel(dest, audit):
    name = dest.stem
    args = ["lean", "-o", str(dest.with_suffix(".olean")), str(dest)]
    print("::group::"+name, flush=True)
    print(hashlib.sha256(dest.read_bytes()).hexdigest()+"  "+dest.name, flush=True)
    print("+ "+" ".join(args), flush=True)
    p = subprocess.run(args, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = p.stdout.decode("utf-8",errors="replace")
    print(output, end="" if output.endswith("\n") else "\n", flush=True)
    print("Lean exit "+str(p.returncode), flush=True)
    log = Path(name+".log")
    log.write_text(output, encoding="utf-8")
    code = 0
    if audit:
        code = subprocess.run([sys.executable, str(root/"evidence"/base/"checks/audit_lean_log.py"),
                               str(dest), str(log)],env=env).returncode
    print("::endgroup::", flush=True)
    if p.returncode or code:
        raise SystemExit(p.returncode or code)
for original, filename in [
    ("statements/erdos-132", "OMAStatements/S_erdos_132"),
    ("reductions/erdos-132.R1", "OMAReductions/R_erdos_132_R1"),
    ("reductions/erdos-132.R1.H1.R1", "OMAReductions/R_erdos_132_R1_H1_R1")
]:
    dest=Path(filename+".lean")
    dest.parent.mkdir(exist_ok=True)
    shutil.copyfile(root/"upstream"/(original+".lean"),dest)
    kernel(dest,False)
for checkout, path in sources:
    module=path.split("/")[-1]
    dest=Path(module+".lean")
    if checkout=="canonical":
        problem,blob,name=canonical[module]
        raw=(root/"upstream/proofs"/(problem+".lean")).read_bytes()
        assert subprocess.check_output(["git","hash-object","--stdin"],input=raw).decode().strip()==blob
        assert raw.count(b"theorem OMA.solution :")==1
        result=raw.replace(b"theorem OMA.solution :", ("theorem OMA."+name+" :").encode())
        dest.write_bytes(result+b"\n#print axioms OMA."+name.encode()+b"\n")
    else:
        src=root/checkout/base/(path+".lean")
        shutil.copyfile(src,dest)
        if path in ["finite/PlanarGram","lines/CollinearRare","finite/FrequencyBudget","finite/SaturatedEven"]:
            assert dest.read_bytes()==(root/"finite"/base/(path+".lean")).read_bytes()
    kernel(dest,True)
