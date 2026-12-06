"""Check every free population-21 completion of the original 12-coordinate class."""
import json
import os
import shutil
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent/"census"
sys.path.insert(0, str(CENSUS))
from accepted_capacities import restore_capacities
from forward_tables import render_tables
from native_project import configure
from ranged_catalogue import check_prefix

build, prior, executable = (Path(arg).resolve() for arg in sys.argv[1:4])
stock, compiler, restore = configure(build, prior, executable)
caps = restore_capacities(build, compiler)["capacities"]
for dependency in ("TruthColumns", "TruthSelections"):
    shutil.copyfile(HERE.parent/"lean"/(dependency+".lean"), build/(dependency+".lean"))
restore("TwoBlockCensus")
words = json.loads((HERE/"matrix/rank20-class1461.json").read_bytes())["words"]
assert len(words) == 8446 and words == sorted(set(words))
namespace = "FourTermInterval.Rank20Class1461"


def compile_source(name, imports, space, lines):
    header = ["import "+mod for mod in imports] + [
        "", "namespace "+space,
        "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
        "set_option maxRecDepth 131072", "set_option maxHeartbeats 0", ""]
    (build/(name+".lean")).write_text("\n".join(header+lines+["", "end "+space, ""]),
                                    encoding="utf-8", newline="\n")
    stock.kernel(build, name)


base = "Rank20PhysicalPrefixBase"
compile_source(base, ["TwoBlockCensus", "ForwardCap44"], namespace, render_tables(45, caps))
module = "Rank20PhysicalPrefix1461"
counts = check_prefix(45, 12, 1461, 21, words, caps, 1024, base, namespace, module, compile_source)
assert counts["nodes"] == 1340591 and counts["start_banned"] == 47168
compile_source("Rank20RightPrefix1461", [module], namespace, [
    "theorem right_covered {s : Nat → Bool} (free : Free s 90)",
    "    (initial : mask s 45 12 = 1461) (size : count s 45 45 = 21) : mask s 45 45 ∈ words := by",
    "  let t : Nat → Bool := fun i => s (45+i)",
    "  have legal : Free t 45 := by",
    "    intro a d pos room p0 p1 p2 p3",
    "    exact free (45+a) d pos (by omega) p0",
    "      (by simpa only [t,Nat.add_assoc] using p1)",
    "      (by simpa only [t,Nat.add_assoc] using p2)",
    "      (by simpa only [t,Nat.add_assoc] using p3)",
    "  have root : mask t 0 12 = 1461 := by simpa only [t,Erdos142Interval90.TwoBlockCensus.shift_mask,Nat.add_zero] using initial",
    "  have pop : count t 0 45 = 21 := by simpa only [t,count_translate,Nat.add_zero] using size",
    "  simpa only [t,Erdos142Interval90.TwoBlockCensus.shift_mask,Nat.add_zero] using covered t legal root pop",
])
audit = stock.audit(build, "Rank20PrefixAudit", [
    (module, namespace+".covered"), ("Rank20RightPrefix1461", namespace+".right_covered")])
receipt = dict(worker=os.environ["GITHUB_SHA"], compiler=compiler, command=sys.argv,
               source_class=1461, original_population=21, exit_status=0, axioms=audit, **counts)
(build/"rank20-physical-prefix.json").write_text(json.dumps(receipt, indent=2)+"\n")
print(json.dumps(receipt), flush=True)
