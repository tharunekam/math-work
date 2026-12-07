from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys

root = Path.cwd()
out = root / "result"
stage = root / "stage"
formal = root / "formal"
lean = (out / "lean-exe.txt").read_text(encoding="utf-8").strip()
paths = (out / "lean-path.txt").read_text(encoding="utf-8").strip().split(os.pathsep)
env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(stage), *(str((formal / x).resolve()) for x in paths)])}
allowed = {"propext", "Classical.choice", "Quot.sound"}
groups = {
    "core": ["Ray", "FiniteNeighbors", "TransfiniteSelection", "IndependentSchedule"],
    "ordinal": ["InitialOrdinal"],
    "reservoir": ["RayReservoir", "ReservoirChoice", "PlaneStep", "PlaneRound", "PlaneLimit", "RankTree", "RankedRequests", "RankedSweep", "RankedLimit", "RegularCliqueSelection", "SingularCardinalLayers", "SingularIndependentPiece", "SingularCliqueSelection", "CofinalRequests", "TreeRequests", "MappedTree", "FinitePowers"],
    "cardinal_core": ["WellFoundedColoring", "IndexedMapColoring", "FinitelyEnumeratedColoring", "FiberwiseLex", "ConstantOrderCopy", "IndependentOrderCopy", "FiniteListIndependentCopy", "HomogeneousOrdinalProducts", "SmallOrderCover", "PredecessorMapSharpness", "IndexedMapPresentation", "EnumeratedMapColoring", "EnumeratedFreeClass", "ProjectedSlots", "SingularMappingBounds", "SingularMappingDiagonal", "SingularMappingTransport", "SingularMappingCardinals", "CountableForwardHull", "CountableMapColoring", "CountableMapFreeSet", "BoundedMapFreeSet", "CountableColumnSelection", "CountableNormalForm", "Ray", "RegularCliqueSelection", "SingularCardinalLayers", "SingularIndependentPiece", "SingularCliqueSelection", "CofinalPowers", "SingularFreeReservoir", "SingularFreeRows", "PolarizedFiniteMaps", "LabeledFiniteRectangles", "CofinalBucketSequence", "CountableBucketCover", "FiniteRightPartitions", "TwoSidedRectangle", "UncountableCrossMaps", "FiniteSimultaneousRectangles", "IndependentColumnAssembly", "FiniteBlockTranslation", "CofiniteOrdinalCopy", "BoundedFreeReservoir", "BoundedFreeUnion", "HajnalBoundedFreeSet", "SingularFreeUnion", "HajnalCountableFreeSet"],
    "square": ["WellFoundedColoring", "IndexedMapColoring", "FinitelyEnumeratedColoring", "FiberwiseLex", "ConstantOrderCopy", "IndependentOrderCopy", "FiniteListIndependentCopy", "HomogeneousOrdinalProducts", "SmallOrderCover", "PredecessorMapSharpness", "IndexedMapPresentation", "EnumeratedMapColoring", "EnumeratedFreeClass", "ProjectedSlots", "SingularMappingBounds", "SingularMappingDiagonal", "SingularMappingTransport", "SingularMappingCardinals", "CountableForwardHull", "CountableMapColoring", "CountableMapFreeSet", "BoundedMapFreeSet", "CountableColumnSelection", "CountableNormalForm", "CofinalPowers", "OrdinalCopyTransport", "OmegaSquared", "FinitePowerOrdinal", "OmegaToOmega", "OrdinalModels", "OrdinalProductModel", "CountableOrdinalPowers", "FiniteOrdinalPlan", "CountableLimitOrdinals", "CountableOrdinalStrips", "SingularFreeReservoir", "SingularFreeRows", "PolarizedFiniteMaps", "LabeledFiniteRectangles", "CofinalBucketSequence", "CountableBucketCover", "FiniteRightPartitions", "TwoSidedRectangle", "UncountableCrossMaps", "FiniteSimultaneousRectangles", "IndependentColumnAssembly", "FiniteBlockTranslation", "CofiniteOrdinalCopy", "BoundedFreeReservoir", "BoundedFreeUnion", "HajnalBoundedFreeSet", "SingularFreeUnion", "HajnalCountableFreeSet", "HajnalOrdinalStrips", "BoundedOrdinalStrips", "HajnalBoundedOrdinalStrips", "InitialOrdinal", "IndependentOrderCopyOnEmbedding", "MixedOrdinalSum", "RaylessOrdinalProducts"],
    "finite": ["HomogeneousPairs", "LexColumns", "FiniteRayColumns", "CofinalBucketSequence", "CountableBucketCover", "WeightedRaylessRepresentatives", "CountableCrossNeighbors", "RaylessCountableRectangle", "RaylessBlockRectangles", "FiniteOmegaOrdinal", "IndependentOrderCopyOnEmbedding", "InitialOrderCopyInSubset", "RaylessInitialSums", "RegularStrip", "RegularOrdinalStrips"],
    "blocks": ["LocallyFiniteColumns", "OrdinalBlocks", "ThinGoodColumns"],
}
passed = True
for mod in groups[sys.argv[1]]:
    file = stage / (mod + ".lean")
    audits = re.findall(r"^#print axioms ([\w.]+)$", file.read_text(encoding="utf-8"), re.M)
    command = [lean, "-DwarningAsError=true", "-o", mod + ".olean", file.name]
    proc = subprocess.run(command, cwd=stage, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    stdout = proc.stdout.decode("utf-8", errors="replace")
    print(stdout, flush=True)
    (out / (mod + ".log")).write_bytes(proc.stdout)
    verified = {}
    for decl in audits:
        m = re.search(r"'" + re.escape(decl) + r"' depends on axioms:\s*\[([^\]]*)\]", stdout)
        none = re.search(r"'" + re.escape(decl) + r"' does not depend on any axioms", stdout)
        if m or none:
            verified[decl] = [a.strip() for a in m.group(1).split(",") if a.strip()] if m else []
    diagnostic = bool(re.search(r"(?m)^.*?:\d+:\d+: (error|warning):", stdout))
    accepted = bool(audits) and proc.returncode == 0 and len(verified) == len(audits) and not diagnostic and all(set(v) <= allowed for v in verified.values())
    record = {"source_commit": os.environ["GITHUB_SHA"], "canonical_base": os.environ["CANONICAL"],
              "formal_conjectures": os.environ["FORMAL"], "mathlib": os.environ["MATHLIB"],
              "lean": (out / "lean-version.txt").read_text(encoding="utf-8").strip(), "command": command,
              "module": mod, "source_sha256": sha256(file.read_bytes()).hexdigest(),
              "stdout_sha256": sha256(proc.stdout).hexdigest(), "exit": proc.returncode,
              "audits": verified, "expected": audits, "accepted": accepted}
    print(json.dumps(record), flush=True)
    (out / (mod + ".json")).write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    passed = passed and accepted
sys.exit(0 if passed else 1)
