"""Generate the semantic join between the finite arithmetic chart and the field witnesses."""
from pathlib import Path
import sys
out=Path(sys.argv[1]);out.mkdir(exist_ok=True,parents=True)
names=[f'negative{i:03d}' for i in range(166)]
preamble='\n'.join(f'import Degree22Batch{i:02d}' for i in range(8))+'''
import Degree22ChartData
namespace MathFleet.W104.Degree22
open MathFleet.W104.Degree22Chart OMA.S_oeis_a401119
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
'''
s=preamble+'\ndef allNegativeRows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) := '+' ++ '.join(names)+'\n'
s+='theorem allNegativeRows_checked : allNegativeRows.all degree22LogRowCheck=true := by\n  simp [allNegativeRows, List.all_append,'+','.join(n+'_checked' for n in names)+']\n'
s+='''
theorem keys_are_verified : (List.range 10561).map readKey=allNegativeRows.map Prod.fst := by decide +kernel

theorem negativeKey_sound (i : ℕ) : 6≤diffUnif 22 (keyAt i) := by
  have hm : keyAt i ∈ (List.range 10561).map readKey :=
    List.mem_map.mpr ⟨i%10561, List.mem_range.mpr (Nat.mod_lt _ (by decide)), rfl⟩
  rw [keys_are_verified] at hm
  obtain ⟨⟨v,b,pairs⟩,hr,hv⟩ := List.mem_map.mp hm
  change v=keyAt i at hv
  rw [← hv]
  exact degree22_log_collision_six (List.all_eq_true.mp allNegativeRows_checked _ hr)

#print axioms negativeKey_sound
end MathFleet.W104.Degree22
'''
(out/'Degree22NegativeIndex.lean').write_text(s)
