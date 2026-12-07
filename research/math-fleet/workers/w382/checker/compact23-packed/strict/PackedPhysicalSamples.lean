import PackedPhysicalDecision

namespace Erdos142Interval90.PhysicalDecision.Packed.Sample
open FourTermInterval FourTermInterval.Extrema
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def rows : List Entry := [
  ⟨12542301705959, 17, "02FG"⟩,
  ⟨15015984830183, 17, "02FG"⟩,
  ⟨15178596224462, 17, "02FG"⟩,
  ⟨15646690378679, 17, "02FG"⟩,
  ⟨15887208547255, 17, "02FG"⟩,
  ⟨21672452997863, 17, "02FG"⟩,
  ⟨23288074016487, 17, "02FG"⟩,
  ⟨23880797263591, 17, "02FG"⟩]

theorem checked : rows.all Entry.check = true := by decide +kernel

theorem upper {entry : Entry} (member : entry ∈ rows) {s : Nat → Bool}
    (free : Free s 90) (fixed : mask s 0 45 = entry.left) :
    count s 45 45 ≤ entry.upper := rows_sound checked member free fixed

#print axioms checked
#print axioms upper
end Erdos142Interval90.PhysicalDecision.Packed.Sample
