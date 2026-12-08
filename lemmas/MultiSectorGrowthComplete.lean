import MultiSectorGrowthSharp
import MultiSectorGrowthWitness

namespace MultiSectorGrowthComplete
open MultiSectorMinimum (Admissible deficit width)
open MultiSectorGrowthTable (target targetWidth increments)

/-- Explicit witnesses at every larger minimum. -/
theorem attainable (r : Nat) (lo : 17≤r) (hi : r≤57) :
    ∃ xs : List (Nat × Nat), xs.length = r ∧ deficit xs = target r ∧
      width xs = targetWidth r ∧ Admissible xs := by
  obtain ⟨hz,_,_,_,_,cap⟩ := MultiSectorGrowthTable.bounds r lo hi
  obtain ⟨len,hd,hw,gap⟩ := MultiSectorGrowthWitness.realizes r (increments r) hz
  let xs := MultiSectorGrowthWitness.tuple r (increments r)
  have d : deficit xs = target r := hd
  have w : width xs = targetWidth r := hw
  exact ⟨xs,len,d,w,gap,by rw [w,d]; exact cap⟩

/-- The least deficit in the joint dyadic problem for every sector count
from 1 through 57. -/
def minimum (r : Nat) : Nat := if r ≤ 16 then MultiSectorWitness.minimum r else target r

theorem greatest_lower_bound {r m : Nat} (lo : 1≤r) (hi : r≤57) :
    (∀ xs : List (Nat × Nat), xs.length = r → Admissible xs → m ≤ deficit xs) ↔
      m ≤ minimum r := by
  by_cases small : r ≤ 16
  · simpa [minimum,small] using (MultiSectorMinimum.greatest_lower_bound (m:=m) lo small)
  · simp only [minimum,small,↓reduceIte]
    constructor
    · intro h
      obtain ⟨xs,len,hd,_,adm⟩ := attainable r (by omega) hi
      exact hd ▸ h xs len adm
    · intro hm xs len adm
      have b := MultiSectorGrowthSharp.lower xs (by omega) (by omega) adm
      exact Nat.le_trans (len ▸ hm : m ≤ target xs.length) b

end MultiSectorGrowthComplete
