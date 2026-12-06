"""Check independent native modules, preserving each command and any direct failures."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
workspace = Path(os.environ["GITHUB_WORKSPACE"])
run = Path("research/math-fleet/workers/w50/runs/20261204-erdos132/")
stage = Path.cwd()
task = sys.argv[1]
groups = {
  "catalogue": [
    [
      "fleet",
      "finite",
      [
        "ThirteenCutCore",
        "PlanarGram"
      ]
    ],
    [
      "express",
      "rings",
      [
        "RegularChordAngles",
        "RegularChordOrder",
        "RegularChordFibers"
      ]
    ],
    [
      "evidence",
      "finite",
      [
        "RegularExceptionalModelsGeometry",
        "RegularExceptionalModels"
      ]
    ],
    [
      "upstream",
      "statements",
      [
        "OMAStatements.S_erdos_132"
      ]
    ],
    [
      "fleet",
      "finite",
      [
        "ExtensionCensusCore",
        "ExtensionCensusGeometry"
      ]
    ],
    [
      "evidence",
      "finite",
      [
        "IndexedOctalEncoding",
        "FinitePaletteCensus",
        "PackedTriangle",
        "EqualityPattern",
        "ReindexedPattern",
        "ThirteenWordOrbitCore",
        "ThirteenOrbitRepresentatives",
        "ThirteenOrbitGeometry",
        "ThirteenOrbitRealization",
        "ThirteenRegularRealization"
      ]
    ],
    [
      "lattice",
      "finite",
      [
        "TriangularModels",
        "TriangularWordModels",
        "TriangularWordCatalogue",
        "LatticeRareExamples"
      ]
    ],
    [
      "lattice",
      "incidence",
      [
        "EisensteinTernary",
        "EisensteinTriangleFamily",
        "EisensteinPlanarSites",
        "TriangularWordPhysicalCounts"
      ]
    ],
    [
      "evidence",
      "incidence",
      [
        "TriangularWordGeometry",
        "TriangularWordPhysicalModel"
      ]
    ],
    [
      "evidence",
      "finite",
      [
        "TriangularRepresentativeIndex",
        "ThirteenCensusExistence",
        "ThirteenCensusRealized"
      ]
    ],
    [
      "evidence",
      "finite",
      [
        "ThirteenNineOrbit",
        "NineCoreCanonicalCount",
        "ThirteenRealizedNine"
      ]
    ],
    [
      "evidence",
      "finite",
      [
        "ThirteenWordOrbitCore",
        "ThirteenOrbitRepresentatives",
        "RhombusPolarization"
      ]
    ],
    [
      "fleet",
      "finite",
      [
        "ThirteenCutCore",
        "ExtensionCensusCore",
        "ExtensionCensusGeometry"
      ]
    ],
    [
      "evidence",
      "finite/extremal-spectra",
      [
        "ThirteenExtremalSpectra00",
        "ThirteenExtremalSpectra01",
        "ThirteenExtremalSpectra02",
        "ThirteenExtremalSpectra03",
        "ThirteenExtremalSpectra04",
        "ThirteenExtremalSpectra05",
        "ThirteenExtremalSpectra06"
      ]
    ],
    [
      "evidence",
      "finite/full-spectra",
      [
        "ThirteenRigidSpectra00",
        "ThirteenRigidSpectra01",
        "ThirteenRigidSpectra02",
        "ThirteenRigidSpectra03",
        "ThirteenRigidSpectra04",
        "ThirteenRigidSpectra05",
        "ThirteenRigidSpectra06",
        "ThirteenRigidSpectra07",
        "ThirteenRigidSpectra08",
        "ThirteenRigidSpectra09",
        "ThirteenRigidSpectra10",
        "ThirteenRigidSpectra11",
        "ThirteenRigidSpectra12",
        "ThirteenRigidSpectra13",
        "ThirteenRigidSpectra14",
        "ThirteenRigidSpectra15",
        "ThirteenRigidSpectra16",
        "ThirteenRigidSpectra17",
        "ThirteenRigidSpectra18",
        "ThirteenRigidSpectra19",
        "ThirteenRigidSpectra20",
        "ThirteenRigidSpectra21",
        "ThirteenRigidSpectra22",
        "ThirteenRigidSpectra23",
        "ThirteenRigidSpectra24",
        "ThirteenRigidSpectra25",
        "ThirteenFullRigidity"
      ]
    ],
    [
      "upstream",
      "statements",
      [
        "OMAStatements.S_erdos_132"
      ]
    ],
    [
      "evidence",
      "finite",
      [
        "IndexedOctalEncoding",
        "FinitePaletteCensus",
        "PackedTriangle",
        "EqualityPattern",
        "ReindexedPattern",
        "ThirteenOrbitGeometry",
        "ThirteenNineOrbit",
        "NineCorePhysicalSpectrum"
      ]
    ],
    [
      "fleet",
      "finite",
      [
        "PlanarGram"
      ]
    ],
    [
      "fleet",
      "lines",
      [
        "CollinearRare"
      ]
    ],
    [
      "evidence",
      "finite",
      [
        "ThirteenExceptionalPencils",
        "RigidRareRanks",
        "PhysicalRareRanks",
        "ThirteenHighestDistances"
      ]
    ],
    [
      "evidence",
      "finite",
      [
        "ThirteenCensusHighest"
      ]
    ],
    [
      "evidence",
      "finite",
      [
        "CircleChordProgressions",
        "CyclicRimGeometry",
        "ComplexMetricSimilarity",
        "ThirteenMetricRigidity",
        "ThirteenMetricSimilarity"
      ]
    ],
    [
      "evidence",
      "finite",
      [
        "ThirteenWordOrbitCore",
        "ThirteenOrbitRepresentatives",
        "ThirteenDegreeMoments",
        "ThirteenFingerprint"
      ]
    ],
    [
      "evidence",
      "finite/orbit-fingerprints",
      [
        "ThirteenFingerprint00",
        "ThirteenFingerprint01",
        "ThirteenFingerprint02",
        "ThirteenFingerprint03",
        "ThirteenFingerprint04",
        "ThirteenFingerprint05",
        "ThirteenFingerprint06",
        "ThirteenFingerprint07",
        "ThirteenFingerprint08",
        "ThirteenFingerprint09",
        "ThirteenFingerprint10",
        "ThirteenFingerprint11",
        "ThirteenFingerprint12",
        "ThirteenFingerprintSeparation"
      ]
    ],
    [
      "upstream",
      "statements",
      [
        "OMAStatements.S_erdos_132"
      ]
    ],
    [
      "fleet",
      "finite",
      [
        "ThirteenCutCore",
        "ExtensionCensusCore",
        "ExtensionCensusGeometry"
      ]
    ],
    [
      "evidence",
      "finite",
      [
        "IndexedOctalEncoding",
        "FinitePaletteCensus",
        "PackedTriangle",
        "EqualityPattern",
        "ReindexedPattern",
        "ThirteenOrbitGeometry",
        "ThirteenOrbitIdentification",
        "ThirteenUniqueOrbitCensus"
      ]
    ],
    [
      "fleet",
      "finite",
      [
        "ExactSpectrumFrequency"
      ]
    ],
    [
      "evidence",
      "finite",
      [
        "RegularRimRootSets",
        "ThirteenRegularExceptions",
        "ThirteenRegularShapes",
        "SpectrumPacking",
        "ExactCensusFrequency",
        "ThirteenUnlabelledRigidity",
        "ThirteenSimilarityClasses",
        "ThirteenGeometricCatalogue",
        "ThirteenPhysicalHistogram"
      ]
    ]
  ]
}
sources = {}
for checkout, folder, names in groups[task]:
    for name in names:
        if checkout == "upstream":
            path = workspace / checkout / folder / "erdos-132.lean"
        else:
            path = workspace / checkout / run / folder / (name + ".lean")
        sources[name] = path

dependencies = {
    name: re.findall(r"^\s*(?:(?:public|meta)\s+)*import\s+([\w.]+)", path.read_text(encoding="utf-8"), re.M)
    for name, path in sources.items()
}
if sys.argv[2] == "cache":
    imports = sorted({item for entries in dependencies.values() for item in entries
                      if item == "Mathlib" or item.startswith("Mathlib.")})
    # The official problem source imports all Mathlib, so the physical gate
    # fetches its entire pinned library without modifying that declaration.
    modules = [] if "Mathlib" in imports else imports
    subprocess.run(["lake.exe", "exe", "cache", "get", *modules], check=True)
    actual = subprocess.check_output(["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True).strip()
    if actual != "0df444a360eaa60ab8c11dca51a86af692955474":
        raise ValueError("Unexpected Mathlib checkout " + actual)
    sys.exit(0)

ordered = []
def visit(name):
    if name not in ordered:
        for required in dependencies[name]:
            if required in sources:
                visit(required)
        ordered.append(name)
for name in ("ThirteenGeometricCatalogue", "ThirteenPhysicalHistogram"):
    visit(name)
env = os.environ.copy()
for folder in ("coverage", "frequency", "nine", "histogram"):
    artifact = workspace / folder
    for row in (artifact / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        sha, filename = row.split("  ", 1)
        path = artifact / filename
        if path.parent != artifact or hashlib.sha256(path.read_bytes()).hexdigest() != sha:
            raise ValueError("Archive member mismatch " + filename)
for name in ("ThirteenOrbitRepresentatives", "ThirteenWordOrbitCore"):
    copy = workspace / "coverage" / (name + ".lean")
    if copy.read_bytes() != sources[name].read_bytes():
        raise ValueError("The actual representative system differs from the coverage certificate")
env["LEAN_PATH"] = os.pathsep.join([str(stage), str(workspace / "coverage"),str(workspace / "frequency"),str(workspace / "nine"),str(workspace / "histogram"),env.get("LEAN_PATH","")])
results = workspace / "results"
results.mkdir(exist_ok=True)
report = {
    "group": task,
    "lean": subprocess.check_output(["lean", "--version"], text=True).strip(),
    "inputs": {checkout:subprocess.check_output(["git", "-C", str(workspace / checkout), "rev-parse", "HEAD"], text=True).strip()
               for checkout in ("evidence", "fleet", "formal", "express", "lattice", "upstream")},
    "modules": {}
}
reusable = {}
for folder, artifact_id in (("unique-components",16002257798),("rigid-components",15991506033)):
    proof = workspace / folder
    original = json.loads((proof / "receipt.json").read_text(encoding="utf-8"))["modules"]
    for name, receipt in original.items():
        if receipt["status"] != "PASS" or name not in sources:
            continue
        if folder == "rigid-components" and not re.fullmatch(r"Thirteen(?:Rigid|Extremal)Spectra[0-9]{2}",name):
            continue
        local = Path(*name.split(".")).with_suffix(".lean")
        member = proof / "accepted" / local
        if member.is_file() and member.read_bytes() == sources[name].read_bytes():
            reusable[name] = (member,receipt,artifact_id)
failed = set()
for name in ordered:
    missing = failed.intersection(dependencies[name])
    if missing:
        failed.add(name)
        report["modules"][name] = {"status":"BLOCKED", "failed_imports":sorted(missing)}
        print("Blocked " + name + " on " + ", ".join(sorted(missing)), flush=True)
        continue
    source = sources[name]
    local = Path(*name.split(".")).with_suffix(".lean")
    local.parent.mkdir(exist_ok=True, parents=True)
    shutil.copyfile(source, local)
    if name in reusable:
        member, rec, aid = reusable[name]
        shutil.copyfile(member.with_suffix(".olean"),local.with_suffix(".olean"))
        report["modules"][name] = dict(rec,reused_artifact=aid)
        print("Restored exact checked source and olean " + name,flush=True)
        continue
    command = ["lean", "-j1", "-o", str(local.with_suffix(".olean")), str(local)]
    sha = hashlib.sha256(local.read_bytes()).hexdigest()
    print("::group::" + name, flush=True)
    print("+ " + " ".join(command), flush=True)
    print(sha + "  " + str(local), flush=True)
    process = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
    output = process.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")
    print(output, end="" if output.endswith("\n") else "\n", flush=True)
    path = results / (name + ".log")
    path.write_bytes(output.encode("utf-8"))
    allowed = {"propext","Quot.sound","Classical.choice"}
    declarations = {marked:[word.strip() for word in axioms.split(",") if word.strip()]
                    for marked,axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",output)}
    declarations.update({marked:[] for marked in re.findall(r"'([^']+)' does not depend on any axioms",output)})
    hole = "sorryAx" in output or re.search(r"declaration uses [`']sorry[`']",output)
    accepted = not process.returncode and not hole and all(set(required)<=allowed for required in declarations.values())
    if name == "OMAStatements.S_erdos_132":
        accepted = process.returncode == 0
    else:
        extra = subprocess.run([sys.executable, str(workspace / "fleet" / run / "checks/audit_lean_log.py"),
                                str(local), str(path)], env=env)
        accepted = accepted and extra.returncode == 0
    report["modules"][name] = {"status":"PASS" if accepted else "FAIL","command":command,
                               "source_sha256":sha,"exit_code":process.returncode,"axioms":declarations}
    if accepted:
        for suffix in (".lean", ".olean"):
            target = results / "accepted" / local.with_suffix(suffix)
            target.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(local.with_suffix(suffix), target)
    else:
        failed.add(name)
    (results / "receipt.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print("Lean exit " + str(process.returncode), flush=True)
    print("::endgroup::", flush=True)
print("Failed imports and direct errors: " + json.dumps(sorted(failed)), flush=True)
sys.exit(bool(failed))
