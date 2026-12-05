"""Pack a covering tree's terminal cubes into independent propagation lanes."""
from pathlib import Path
import hashlib
import json
import sys

base = Path(__file__).resolve().parent
sys.path.insert(0, str(base / "upstream"))
from packed import N, pack, propagate, row_reference, unpack

data = json.loads((base / "residual-1146-tree.json").read_text())
terminal = []
def descend(node, red, blue):
    item = data["nodes_postorder"][node]
    if "point" not in item:
        terminal.append((red, blue))
        return f".leaf {len(terminal)-1}"
    p = item["point"]
    a = descend(item["true"], red | (1 << p), blue)
    b = descend(item["false"], red, blue | (1 << p))
    return f".split {p} ({a}) ({b})"

tree = descend(data["root"], data["red"], data["blue"])
w = len(terminal)
rows = [[sum(((cube[side] >> p) & 1) << j for j, cube in enumerate(terminal))
         for p in range(N)] for side in (0, 1)]
r, b = [pack(x, w) for x in rows]
ended = propagate(w, r, b)
other = row_reference(w, *rows)
assert ended[0] == 0 == other[0] and ended[3] == other[3]
fuel = ended[3]
print(f"all {w} lanes closed in {fuel} sweeps from unpropagated pins")
pins = ", ".join(f"({p}, {str(v).lower()})" for p, v in data["pins"])
source = f"""import PackedCover
import StagedSweep
import PinnedStart

namespace Green14Packed.Sweep.Iteration.Residual1146

/-- The original board pins, followed by the 17 decisions leading to W04 state 1146. -/
def pins : List (Fin 218 × Bool) := [{pins}]
private def start : State := ⟨{hex(data['red'])}, {hex(data['blue'])}, 1⟩
private def tree : CubeCover := {tree}
private def reds : Nat := {hex(r)}
private def blues : Nat := {hex(b)}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem sameStart : pinState pins ⟨0,0,1⟩ = start := by rfl

private theorem covering : covers {w} reds blues tree start = true := by decide +kernel

private theorem allDead : killed {w} (fun _ => Green14Packed.lowMask (218*{w})) {fuel}
    (packedStart {w} reds blues) = true := by decide +kernel

theorem no_coloring {{c : Nat → Bool}} (nr : NoRedTriples c) (nb : NoBlueRuns c)
    (assignments : agrees c pins) : False := by
  have real := seeded pins assignments
  rw [sameStart] at real
  obtain ⟨l, hl, live⟩ := cover_sound tree start covering real
  exact killed_sound hl nr nb _ _ _ allDead live

#print axioms no_coloring

end Green14Packed.Sweep.Iteration.Residual1146
"""
(base / "Residual1146.lean").write_text(source)
receipt = {"source_sha256": hashlib.sha256(source.encode()).hexdigest(),
           "board_positions": N, "preassigned_pins":len(data["pins"]),
           "terminal_lanes":w, "packed_sweeps":fuel, "row_model_sweeps":other[3],
           "final_active_mask":ended[0]}
(base / "residual-1146-native.json").write_text(json.dumps(receipt, indent=2) + "\n")
