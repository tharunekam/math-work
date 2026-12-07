"""Generate bounded Horner transitions with the original exact public meaning."""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import sys

base = Path(__file__).resolve().parent
output = Path(sys.argv[1]).resolve()
spec = importlib.util.spec_from_file_location("original_horner", base.parent/"generate-horner.py")
original = importlib.util.module_from_spec(spec)
spec.loader.exec_module(original)
original.generate(output)
manifest_path = output / "manifest.json"
rows = json.loads(manifest_path.read_bytes())
def add(name, code):
    raw = code.encode("utf-8")
    (output/(name+".lean")).write_bytes(raw)
    declarations = [line.removeprefix("#print axioms ") for line in code.splitlines()
                    if line.startswith("#print axioms ")]
    rows.append({"name":name, "bytes":len(raw),"sha256":sha256(raw).hexdigest(),
                 "declarations":declarations})

ns="Fleet687.Rosser.Horner"
add("HornerIntervals",(base/"HornerIntervals.lean").read_text(encoding="utf-8"))
core=json.loads((base/"bounded-rows.json").read_bytes())
if core["roots"]!=["30358820","25214538"] or core["full_recurrence_fallbacks"] or len(core["bands"])!=509:
    raise ValueError("incorrect original ground identity")
choices = []
for i, row in enumerate(core["bands"]):
    if row["j"] != i+3 or not 1 <= core["widths"][i] <= 9:
        raise ValueError("incorrect finite table index")
    choices.append("("+row["prior_cap"]+","+row["tail_cap"]+","+str(core["widths"][i])+")")
common="""import HornerSegments
import HornerIntervals

namespace Fleet687.Rosser.Horner

private def advice : Array (Nat × Nat × Nat) := #[CHOICES]

private def clipped (s : Array Nat) (j : Nat) : Array Nat :=
  let entry := advice[j-3]!
  certifiedBand 1229 (2^25) j entry.1 entry.2.1 entry.2.2 s

def boundedAdvance (i : Nat) (s : Array Nat) : Array Nat := (groups[i]!).foldl clipped s

theorem boundedAdvance_eq (i : Nat) (s : Array Nat) : boundedAdvance i s = advance i s := by
  exact congrArg (fun update : Array Nat → Nat → Array Nat => (groups[i]!).foldl update s)
    (funext fun t => funext fun j => certifiedBand_eq 1229 (2^25) j
      (advice[j-3]!).1 (advice[j-3]!).2.1 (advice[j-3]!).2.2 t)

end Fleet687.Rosser.Horner
#print axioms Fleet687.Rosser.Horner.boundedAdvance_eq
"""
add("HornerBounded",common.replace("CHOICES",",".join(choices)))
for k in range(81):
    state=f"HornerState{k:03}"
    previous="Array.replicate 2460 0" if k==0 else f"vec{k-1}"
    imports = "import HornerBounded\nimport "+state+"\n" + (f"import HornerState{k-1:03}\n" if k else "")
    module=f"HornerBoundedEdge{k:03}"
    proof=imports+f"""
namespace {ns}
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem short_transition{k} : boundedAdvance {k} ({previous}) = vec{k} := by decide +kernel

theorem bounded_transition{k} : advance {k} ({previous}) = vec{k} :=
  (boundedAdvance_eq {k} ({previous})).symm.trans short_transition{k}
end {ns}
#print axioms {ns}.bounded_transition{k}
"""
    add(module,proof)
final=(output/"HornerFull.lean").read_text(encoding="utf-8").replace("import HornerEdge","import HornerBoundedEdge")
final=final.replace("transition","bounded_transition").replace("full_25_bits","bounded_full_25_bits")
add("HornerBoundedFull",final)
peer_root=Path(sys.argv[2])/"research/math-fleet/workers/w402"
w843=base.parents[2]
peers=[
    ("EndpointMasks",peer_root/"physical-replay/EndpointMasks.lean","9bbfdc2e67decb789adbc975fdd2f579f8b73c9838d992b22f1484c0909cae34"),
    ("TargetPruning",peer_root/"unseeded-pair/memo/TargetPruning.lean","bd061564979f9c76e5fbfce54ad9b45d5983a21497299c682529f95e79f0e98e"),
    ("MaskPaths",peer_root/"unseeded-pair/memo/interior/MaskPaths.lean","14eaf597e9894aff4baccfa683e06122b5d9a3ab4e6ae5443fdfbe82f82e78f4"),
    ("RowPopulation",w843/"research/eleven-thirds/peer/RowPopulation.lean","91421cf948b66d3663dbcee844fdf74e210b31b8da87aee9791c0aab496db23e")]
for module,source,pinned in peers:
    raw=source.read_bytes()
    if sha256(raw).hexdigest()!=pinned:
        raise ValueError("original graph sidecar differs: "+module)
    add(module,raw.decode("utf-8"))
manifest_path.write_bytes((json.dumps(rows,indent=2)+"\n").encode())
print("BOUNDED_HORNER_GENERATED",len(rows),flush=True)
