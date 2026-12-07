import CrossPairWindowPrice
import StructuralUpstream
import OMAReductions.R_Erdos41_erdos_41_R2

namespace Erdos41.CrossPairProgressions
open Filter Set OMA.R_Erdos41_erdos_41_R2

/-- The exact Erdős 41 counting conclusion holds if the lengths of
progressions in the two-sum set are unbounded relative to squared strides. -/
theorem counting_liminf_eq_zero_of_superquadratic (A : Set ℕ)
    (B : NtupleCondition A 3) (infinite : A.Infinite)
    (wide : ∀ C : ℕ, ∃ s w x : ℕ, 0<s ∧ C*(s+1)^2<w ∧
      (∀ i : ℕ, i<w+2 → InTwo (fun a => a∈A) (x+i*s))) :
    atTop.liminf (fun N : ℕ => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) = 0 := by
  classical
  by_contra hz
  obtain ⟨d,_,eventual⟩ := (liminf_ne_zero_iff_cubic_enumeration B infinite).mp hz
  obtain ⟨r,rBound⟩ := eventually_atTop.mp eventual
  let f := Nat.nth (·∈A)
  have strict : StrictMono f := Nat.nth_strictMono infinite
  let D := max (d^3) (f r)
  have cap (i : ℕ) : f i ≤ D*(i+1)^3 := by
    by_cases late : r≤i
    · have z := rBound i late
      rw [mul_pow] at z
      exact z.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · have z : f i ≤ D := (strict.monotone (Nat.le_of_not_ge late)).trans (le_max_right _ _)
      exact z.trans (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨s,w,x,pos,tall,full⟩ := wide (2*D)
  have sites (i : ℕ) : f i∈A := by
    have whole : range f=A := Nat.range_nth_of_infinite infinite
    exact whole ▸ (show f i∈range f from ⟨i,rfl⟩)
  have listUnique : ListTripleBridge.Unique (fun a => a∈A) :=
    (list_B3_iff_upstream (fun a => a∈A)).mpr B
  have price := CrossPairWindowPrice.rank_price listUnique f sites
    (fun _ _ h => strict h) pos full
  have gain : D*(s+1)^3 < w*s := by
    calc
      D*(s+1)^3 = (D*(s+1)^2)*(s+1) := by ring
      _ ≤ (D*(s+1)^2)*(2*s) := Nat.mul_le_mul_left _ (by omega)
      _ = (2*D*(s+1)^2)*s := by ring
      _ < w*s := Nat.mul_lt_mul_of_pos_right tall pos
  have upper := cap s
  omega

end Erdos41.CrossPairProgressions
#print axioms Erdos41.CrossPairProgressions.counting_liminf_eq_zero_of_superquadratic
