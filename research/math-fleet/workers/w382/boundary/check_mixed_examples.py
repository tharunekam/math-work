"""Compile the geometrically mixed 90-site exclusions and audit all exported implications."""
import json
import os
from pathlib import Path
import shutil
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"census"))
from native_project import configure
from accepted_capacities import restore_capacities
build,prior,exe=(Path(v).resolve() for v in sys.argv[1:4])
stock,version,restore=configure(build,prior,exe)
caps=restore_capacities(build,version)["capacities"]
for area,names in [("lean",["TruthColumns","TruthSelections"]),
    ("substitution",["QuarterCatalogue"]),
    ("boundary",["BoundarySites","IntervalPartition","ExactPrefixCapacity","ExactPrefixDecision","ExtremalTail","MixedTail","MixedLayers","MixedForest"])]:
    for name in names:
        shutil.copyfile(HERE.parent/area/(name+".lean"),build/(name+".lean"))
restore("MixedForest")
report=json.loads((HERE/"mixed-examples.json").read_bytes())
exports=[
    ("MixedTail","Erdos142Interval90.Boundary.MixedTail."+name)
    for name in ("progression","verify_sound","gallery","paired_bound")]
exports += [("MixedLayers","Erdos142Interval90.Boundary.MixedTail."+name)
    for name in ("layer_of_gallery","maximum_layer","layered_bound","through_twelve")]
exports += [("MixedForest","Erdos142Interval90.Boundary.MixedForest."+name)
    for name in ("valid_sound","collect_sound","block","append","layer")]
for row in report:
    stem="MixedCase"+str(row["word"])
    shutil.copyfile(HERE/"mixed-examples"/(stem+".lean"),build/(stem+".lean"))
    stock.kernel(build,stem)
    exports.append((stem,"Erdos142Interval90.Boundary."+stem+".upper"))
audit=stock.audit(build,"AuditMixedExamples",exports)
record={"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
        "original_caps":47599167474,"physical_cases":report,"axioms":audit,"exit_status":0}
(build/"mixed-examples.receipt.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(record),flush=True)
