import FiniteGridSegments

namespace MO121687.FiniteGrid

def checkK (g k : ℕ) := checkSegments g k (upperDim k) (lowerDim g k) (segments g k)

def chunkOK (g j : ℕ) : Bool := (List.range 4).all fun t =>
  if 4*j+t<115 then checkK g (4*j+t) else true

theorem groupOK_of_chunks {g : ℕ} (h : ∀ j<29, chunkOK g j=true) : groupOK g=true := by
  apply List.all_eq_true.mpr
  intro k hk
  have hk' := List.mem_range.mp hk
  have hs := List.all_eq_true.mp (h (k/4) (by omega)) (k%4) (List.mem_range.mpr (by omega))
  have he : 4*(k/4)+k%4=k := Nat.div_add_mod k 4
  simpa only [he,if_pos hk'] using hs

end MO121687.FiniteGrid
