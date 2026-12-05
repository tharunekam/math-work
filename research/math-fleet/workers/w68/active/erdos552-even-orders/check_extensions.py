"""Compile independent graph-theoretic modules and their exact dependency chains."""
import importlib.util
import os
from pathlib import Path
import re

spec = importlib.util.spec_from_file_location("graph_check", Path(__file__).with_name("check_classification.py"))
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)
packet = check.packet
prior = check.prior
algebra = check.workspace / "algebra" / os.environ["PRIME_SOURCE"]
source_pins = {
    "W18Counting": "008f73a0ef3c10597af0558afbf8205ce286ae2f",
    "W18Bridge": "c3b48f18a980e940cafc70ed9b4f0b9baba965a6",
    "W18Sidon": "e4c161c909e9bc67c94f62cb703354b4e999130f",
    "W18Defect": "dd5363eea43b9dcd43270e383b4407bd46c3b0cf",
}
specs = []
for name, deps in [("W18Counting", []), ("W18Bridge", ["W18Counting"]),
                   ("W18Sidon", ["W18Bridge"]), ("W18Defect", ["W18Counting"])]:
    specs.append((name, prior / (name + ".lean"), deps, []))


def module(path, namespace, deps, required=()):
    """Check all public theorems and the explicitly requested definitions of this module."""
    text = path.read_text()
    if re.findall(r"^namespace ([\w.]+)$", text, re.M) != [namespace]:
        raise ValueError("Unexpected namespace structure: " + path.name)
    names = re.findall(r"^(?:@\[[^\n]*\]\s*)?(?:theorem|lemma) ([\w']+)\b", text, re.M)
    declared = re.findall(r"^(?:noncomputable )?def ([\w']+)\b", text, re.M)
    for name in required:
        if name not in names and name not in declared:
            raise ValueError("Missing public declaration " + namespace + "." + name)
        if name not in names:
            names.append(name)
    if not names or len(set(names)) != len(names):
        raise ValueError("Missing or duplicate public declarations in " + path.name)
    specs.append((path.stem, path, deps, [namespace + "." + name for name in names]))


module(packet / "regular/OrderDefinition.lean", "W68RegularOrder", [], ["HasOrder"])
module(packet / "regular/OrderAddition.lean", "W68RegularOrder", ["OrderDefinition"])
module(packet / "OddSidon.lean", "W68OddSidon", ["W18Sidon"])
module(packet / "spectral/SixthMomentArithmetic.lean", "W68Erdos552.Spectral", [])
module(packet / "spectral/LeaveCutArithmetic.lean", "W68Erdos552.Spectral", [])
module(packet / "BinaryBands.lean", "W68BinaryBands", [])
module(packet / "BinaryResidues.lean", "W68BinaryResidues", [])
module(packet / "BipartiteMoore.lean", "W68BipartiteMoore", ["W18Counting"])
module(packet / "CyclicSidon.lean", "W68CyclicSidon", ["W18Sidon", "BipartiteMoore"])
module(packet / "construction/AffineHost.lean", "W68AffineHost", [])
for name, deps in [
    ("BinarySwitch", ["AffineHost"]), ("BinaryMatching", ["BinarySwitch"]),
    ("BinaryInsertions", ["BinaryMatching"]), ("BinaryLift", ["BinaryInsertions"]),
    ("BinaryOrder", ["BinaryLift"]), ("BinaryColumns", ["BinaryOrder"]),
    ("BinaryUpper", ["BinaryInsertions"]),
    ("BinaryInterval", ["BinaryColumns", "BinaryOrder", "BinaryBands", "BinaryResidues", "OrderAddition"]),
]:
    module(packet / "construction" / (name + ".lean"), "W68" + name, deps)
module(packet / "spectral/LeaveSymmetries.lean", "W68LeaveSymmetry", ["W18Defect"])
module(packet / "spectral/LeaveEigenvalue.lean", "W68Erdos552.Spectral", [])
module(packet / "spectral/ProjectiveThree.lean", "W68Erdos552.Spectral.ProjectiveThree", [])
for name, digest, deps in [
    ("PrimeOrderRigidity", "2badc31c2312dda0bc659a2cd7d4220708fac8a6", []),
    ("PrimeTrace", "5a2992fa1ccfc5e4204754375254f6bf0d03cf18", ["PrimeOrderRigidity"]),
    ("PrimeCirculant", "d2f88325ed957d2f984711c850823d359d0993cd", ["PrimeTrace"]),
    ("PrimeReconstruction", "42a95f6ee1d14e7dc46221fdd019eeaaadc4c812", ["PrimeCirculant"]),
]:
    path = algebra / (name + ".lean")
    source_pins[name] = digest
    module(path, "W68PrimeOrder", deps)
module(packet / "spectral/PrimeGraph.lean", "W68PrimeGraph", ["PrimeReconstruction", "LeaveSymmetries"],
       ["prime_no_translation_leave"])
module(packet / "spectral/PrimeTransitive.lean", "W68PrimeOrder", [], ["transitiveRelationCyclic"])
module(packet / "spectral/TransitiveLeave.lean", "W68PrimeGraph", ["PrimeGraph", "PrimeTransitive"],
       ["c4_of_prime_transitive_leave"])
module(packet / "spectral/TriangleFreePentagons.lean", "W68TriangleFreePentagons", ["W18Defect"],
       ["pentagons", "local_count"])
check.main(specs, source_pins, ["FormalConjecturesForMathlib.Combinatorics.Basic",
                                "FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey"])
