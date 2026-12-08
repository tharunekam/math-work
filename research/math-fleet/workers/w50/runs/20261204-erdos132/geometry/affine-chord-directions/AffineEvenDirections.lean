import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.AffineHull

private theorem even_cycle_relation (m : ℕ) : 2*(m : ZMod (2*m))=0 := by
  calc
    2*(m : ZMod (2*m)) = ((2*m : ℕ) : ZMod (2*m)) := by push_cast
    _ = 0 := ZMod.natCast_self (2*m)

theorem distinct_antipodal_start {m : ℕ} (hm : 0<m) (i : ZMod (2*m)) :
    i+(m : ZMod (2*m)) ≠ i := by
  intro fixed
  have zero : (m : ZMod (2*m))=0 := by linear_combination fixed
  have divides := (ZMod.natCast_eq_zero_iff m (2*m)).mp zero
  have wrong := Nat.le_of_dvd hm divides
  omega

theorem second_antipodal_step (m : ℕ) (i : ZMod (2*m)) :
    i+(m : ZMod (2*m))+m=i := by linear_combination even_cycle_relation m

/-- A fixed projective direction on an even polygon is realized at exactly two
starting sites, antipodal to one another. At the antipodal step these starts
give the same unordered edge. -/
theorem even_direction_fiber {m : ℕ} (hm : 0<m) (i j s : ZMod (2*m)) :
    2*j+s=2*i+s ↔ j=i ∨ j=i+m := by
  letI : NeZero (2*m) := ⟨by omega⟩
  constructor
  · intro equal
    have doubled : 2*(j-i)=0 := by linear_combination equal
    let v := (j-i).val
    have zero : ((2*v : ℕ) : ZMod (2*m))=0 := by
      change ((2*(j-i).val : ℕ) : ZMod (2*m))=0
      rw [Nat.cast_mul,ZMod.natCast_zmod_val]
      exact doubled
    obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff (2*v) (2*m)).mp zero
    have value : v=m*k := by nlinarith [hk]
    have bound : v<2*m := ZMod.val_lt (j-i)
    have small : k<2 := by
      by_contra! large
      have lower := Nat.mul_le_mul_left m large
      omega
    have either : k=0 ∨ k=1 := by omega
    have recover : (v : ZMod (2*m))=j-i := ZMod.natCast_zmod_val _
    rcases either with h | h
    · have vanished : v=0 := by simpa only [h,Nat.mul_zero] using value
      rw [vanished,Nat.cast_zero] at recover
      exact Or.inl (sub_eq_zero.mp recover.symm)
    · have opposite : v=m := by simpa only [h,Nat.mul_one] using value
      rw [opposite] at recover
      right
      linear_combination -recover
  · rintro (rfl | h)
    · rfl
    · rw [h]
      linear_combination even_cycle_relation m

theorem even_two_directions_four_starts {m : ℕ} (hm : 0<m) (i k s : ZMod (2*m))
    (points : Finset (ZMod (2*m)))
    (two : ∀ j∈points, 2*j+s=2*i+s ∨ 2*j+s=2*k+s) : points.card ≤ 4 := by
  classical
  have sub : points ⊆ {i,i+m,k,k+m} := by
    intro j hj
    rcases two j hj with first | second
    · rcases (even_direction_fiber hm i j s).mp first with eq | eq
      · simp [eq]
      · simp [eq]
    · rcases (even_direction_fiber hm k j s).mp second with eq | eq
      · simp [eq]
      · simp [eq]
  have one := Finset.card_insert_le i ({i+m,k,k+m} : Finset (ZMod (2*m)))
  have two' := Finset.card_insert_le (i+m) ({k,k+m} : Finset (ZMod (2*m)))
  have three := Finset.card_insert_le k ({k+m} : Finset (ZMod (2*m)))
  rw [Finset.card_singleton] at three
  have outer := Finset.card_le_card sub
  omega

end Erdos132.AffineHull
#print axioms Erdos132.AffineHull.distinct_antipodal_start
#print axioms Erdos132.AffineHull.second_antipodal_step
#print axioms Erdos132.AffineHull.even_direction_fiber
#print axioms Erdos132.AffineHull.even_two_directions_four_starts
