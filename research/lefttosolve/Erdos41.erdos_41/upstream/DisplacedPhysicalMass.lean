module

public import DisplacedPhysicalUpstream

/-! A finite lower bound for the number of below-one original physical counts. -/

@[expose] public section
namespace Erdos41.DisplacedPhysicalMass
open Set

def lowTimes (A : Set ℕ) (N : ℕ) : Set ℕ :=
  {T | 0 < T ∧ T ≤ N ∧ ((A ∩ Icc 1 T).ncard:ℝ)/(T:ℝ)^(1/3:ℝ) < (8000/8001:ℝ)}

/-- Eight times the physical length of every cubic window dominates
37m³. The floor at odd m can only lengthen the window. -/
theorem width (j m : ℕ) (ordered : m ≤ j) :
    8*(j+m/2)^3 + 37*m^3 ≤ 8*(j+m)^3 := by
  have half : 8*(j+m/2)^3 ≤ (2*j+m)^3 := calc
    8*(j+m/2)^3 = (2*(j+m/2))^3 := by ring
    _ ≤ (2*j+m)^3 := Nat.pow_le_pow_left (by omega) 3
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ordered
  have expand : (2*(m+d)+m)^3 + 37*m^3 + 42*m^2*d + 12*m*d^2 =
      8*(m+d+m)^3 := by ring
  rw [← expand]
  omega

/-- Through every N at least (3993m)³, the number of physical times
having original real ratio below 8000/8001 is at least 37m³/8. -/
theorem finite_mass (A : Set ℕ) (B : NtupleCondition A 3) (m N : ℕ)
    (large : 64*17769884893 ≤ m) (room : (3993*m)^3 ≤ N) :
    37*m^3 ≤ 8*(lowTimes A N).ncard := by
  obtain ⟨j, lo, hi, good⟩ := DisplacedPhysicalUpstream.real_window A B m large
  let L := (j+m/2)^3
  let U := (j+m)^3
  have positive : 0 < L := Nat.pow_pos (by omega : 0<j+m/2)
  have ordered : L ≤ U := Nat.pow_le_pow_left (by omega : j+m/2≤j+m) 3
  have endLe : U ≤ N := (Nat.pow_le_pow_left hi 3).trans room
  let v (i : Fin (U+1-L)) := L+i.val
  have inj : Function.Injective v := fun _ _ eq => Fin.ext (Nat.add_left_cancel eq)
  have contained : Set.range v ⊆ lowTimes A N := by
    rintro _ ⟨i,rfl⟩
    have pos := i.isLt
    have starts : L ≤ v i := Nat.le_add_right _ _
    have ends : v i ≤ U := by dsimp [v]; omega
    exact ⟨positive.trans_le starts, ends.trans endLe, good _ starts ends⟩
  have finite : (lowTimes A N).Finite :=
    (Set.finite_Iic N).subset (fun _ h => h.2.1)
  have card := Set.ncard_le_ncard contained finite
  rw [Set.ncard_range_of_injective inj] at card
  have length : U+1-L ≤ (lowTimes A N).ncard := by simpa using card
  have bound : 8*L + 37*m^3 ≤ 8*U := width j m (by omega)
  omega

end Erdos41.DisplacedPhysicalMass
#print axioms Erdos41.DisplacedPhysicalMass.width
#print axioms Erdos41.DisplacedPhysicalMass.finite_mass
