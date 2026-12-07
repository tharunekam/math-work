"""Check independent finite-90 reductions with the original Lean kernel and retain per-family receipts."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "forty-with-fourteen-even" / "seed7576119"))
from project import VERSION, prepare

worker, prior, exe, build, output, omission, geometry = map(lambda arg: Path(arg).resolve(), sys.argv[1:])
stock, artifact, digest, records = prepare(worker, prior, exe, build, output, foundations=())
mixed = geometry / "census/opposed20/difference-trace/independent/mixed-front"
omitted = omission / "native/h2-standalone/geometry"

families = [
    ("Outer", [(HERE / "lean", m) for m in ("OuterTail14", "OuterSix", "OuterPhysical")],
     "FourTermInterval.OuterTwenty.", [
        ("OuterTail14", "fourteen_covers"), ("OuterSix", "completion_of_sparse"),
        ("OuterSix", "at_most_six_iff"), ("OuterPhysical", "computed_right_upper")]),
    ("Omission", [(omitted, m) for m in ("RightFootprintOmission", "FootprintExample")],
     "Erdos142Interval90.RightFootprint.", [
        ("RightFootprintOmission", "accepts"), ("FootprintExample", "fourteen_left_suffix_le18"),
        ("FootprintExample", "fourteen_left_suffix_le17"), ("FootprintExample", "sharp_at_17")]),
    ("Geometry", [(geometry / "boundary/mutual21/step-covers/opposed", "OpposedDifferencePacking"),
                   *((mixed, m) for m in ("MixedBlockCut", "MixedGeometryTree", "CompleteLeftFibre"))],
     "Erdos142Interval90.MixedBlockCut.", [
        ("MixedBlockCut", "block_bound"), ("MixedBlockCut", "paired_bound"),
        ("MixedGeometryTree", "GeometryTree.sound"), ("CompleteLeftFibre", "complete_left_fibre")]),
    ("Crossing", [(geometry / "joins", "BalancedCrossingCore"), (mixed, "MixedCentralGeometry")],
     "Erdos142Interval90.BalancedCrossing.", [
        ("MixedCentralGeometry", "first_right_in_inner"),
        ("MixedCentralGeometry", "balanced_crossing_iff_far_site"), ("MixedCentralGeometry", "free_iff_inner_and_far")]),
]

failures = {}
for family, sources, namespace, claims in families:
    first = len(records)
    try:
        for directory, module in sources:
            source = directory / (module + ".lean")
            dest = build / source.name
            shutil.copyfile(source, dest)
            stock.kernel(build, module)
        axioms = stock.audit(build, "Audit" + family, [(m, namespace + n) for m,n in claims])
        receipt = {"commit": os.environ["GITHUB_SHA"], "compiler": VERSION, "run": os.environ["GITHUB_RUN_ID"],
                   "original_artifact": artifact["id"], "original_archive_sha256": digest,
                   "omission_source_commit": "f2acf05e4c56c82939cfcdc54e323b5fc2d1c041",
                   "mixed_geometry_source_commit": "394dc31ce3f3206b01e8b75d078693438dca4aa7",
                   "sources": {m: sha256((d/(m+".lean")).read_bytes()).hexdigest() for d,m in sources},
                   "commands": records[first:], "axioms": axioms, "exit_status": 0}
        (output / (family + "-verified.json")).write_text(json.dumps(receipt, indent=2)+"\n", encoding="utf-8")
    except Exception as error:
        failures[family] = str(error)
        print(f"{family} failed: {error}", flush=True)

if failures:
    raise SystemExit(json.dumps(failures, indent=2))
