"""Assemble a single Lean module for the conditional order-35 target.

Run from the research repository root with Python 3. No network or
other generated artifact is needed to reproduce the Lean source.
"""
import base64
import gzip
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
CAPSULE = ROOT / "research/math-fleet/workers/w878/search/pinned-programs-capsule.json"
TARGET = ROOT / "lemmas/ClassifierPetersenConnectedTarget.lean"
CAPSULE_SHA = "841c82930c10503ba1382dc451166365e4c3ea46f23e045b257bec6902ea9136"

PARTS = [
    "research/math-fleet/workers/w878/excess/Excess.lean",
    "research/math-fleet/workers/w878/excess/Geometry.lean",
    "lemmas/ClassifierRootDistance.lean",
    "lemmas/ClassifierComponentObstruction.lean",
    "lemmas/ClassifierSplit.lean",
    "lemmas/ClassifierSmallComponent.lean",
    "lemmas/ClassifierFibers.lean",
    "lemmas/ClassifierFiberMoments.lean",
    "lemmas/ClassifierFiberLevels.lean",
    "lemmas/ClassifierExterior.lean",
    "lemmas/ClassifierForceSizes.lean",
    "lemmas/ClassifierValidFrame.lean",
    "lemmas/ClassifierCoordinates.lean",
    "lemmas/ClassifierIncidenceMatching.lean",
    "lemmas/ClassifierNoMiddle.lean",
    "lemmas/ClassifierFiveOfCut.lean",
    "lemmas/ClassifierHallGeometry.lean",
    "lemmas/ClassifierDistantDomains.lean",
    "lemmas/ClassifierPetersen.lean",
    "lemmas/ClassifierCutPetersen.lean",
    "lemmas/ClassifierLift.lean",
    "lemmas/ClassifierPetersenMates.lean",
    "lemmas/ClassifierPetersenSheets.lean",
    "lemmas/ClassifierPetersenChart.lean",
    "lemmas/ClassifierPetersenSplit.lean",
    "lemmas/ClassifierPetersenRoutes.lean",
    "lemmas/ClassifierPetersenGauge.lean",
    "lemmas/ClassifierPetersenObstruction.lean",
    "lemmas/ClassifierPetersenCodes.lean",
    "lemmas/ClassifierPetersenModels.lean",
    "lemmas/ClassifierPetersenClassification.lean",
    "lemmas/ClassifierPetersenBoundary.lean",
]

def hash_bytes(data):
    return hashlib.sha256(data).hexdigest()

def capsule_file(name):
    capsule = CAPSULE.read_bytes()
    assert hash_bytes(capsule) == CAPSULE_SHA
    item = json.loads(capsule)["files"][name]
    raw = gzip.decompress(base64.b64decode(item["gzip_base64"], validate=True))
    assert hash_bytes(raw) == item["sha256"]
    return raw.decode()

def clean(source):
    # The selected inputs contain no nested block comments. The declarations
    # imported through open private are now in this very module.
    source = re.sub(r"/-.*?-/", "", source, flags=re.DOTALL)
    assert "/-" not in source and "-/" not in source
    source = re.sub(r"(?m)^(\s*--|import |open private |#print ).*$", "", source)
    source = "\n".join(s.rstrip() for s in source.splitlines())
    return re.sub(r"\n{3,}", "\n\n", source).strip() + "\n"

def assemble():
    normal = capsule_file("Normal35.lean")
    inputs = {"Normal35.lean": hash_bytes(normal.encode())}
    # No tail catalogue or 31-vertex tree search is needed here.
    normal = normal.split("def treeEdge ", 1)[0] + "\ndef Supports " + \
        normal.split("def Supports ", 1)[1].split("def excessIndex ", 1)[0] + \
        "\nend Erdos64Cage35\n"
    parts = [clean(normal)]
    for path in PARTS:
        source = (ROOT / path).read_text()
        inputs[path] = hash_bytes(source.encode())
        if path.endswith("/ClassifierRootDistance.lean"):
            source = source.split("private theorem near_of_walk", 1)[0] + \
                "\nend Cage70.Geometry.RootDistance\n"
        if path.endswith("/ClassifierHallGeometry.lean"):
            source = source.split("abbrev rowNear ", 1)[0] + "\nend Cage70.PartialHall\n"
        if path.endswith("/ClassifierDistantDomains.lean"):
            source = source.split("private theorem ball_swap ", 1)[0] + "\nend Cage70.PartialHall\n"
        parts.append(clean(source))
    target = TARGET.read_text()
    inputs[str(TARGET.relative_to(ROOT))] = hash_bytes(target.encode())
    header, tail = target[target.index("import OMAReductions."):].split("namespace Cage70.Petersen", 1)
    text = "import Mathlib\n" + header + "\n".join(parts) + "\nnamespace Cage70.Petersen" + tail
    finale = ROOT / "lemmas/ClassifierPetersenBoundaryTarget.lean"
    boundary = finale.read_text()
    inputs[str(finale.relative_to(ROOT))] = hash_bytes(boundary.encode())
    text += "\n" + boundary[boundary.index("namespace Cage70.Petersen"):]
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b", text)
    assert len(text.encode()) < 512_000
    return text, inputs

if __name__ == "__main__":
    text, sources = assemble()
    Path("ConnectedTarget.lean").write_text(text)
    print(len(text.encode()), hash_bytes(text.encode()), len(sources))
