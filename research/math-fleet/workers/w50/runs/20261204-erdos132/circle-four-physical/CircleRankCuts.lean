import Mathlib

namespace Erdos132.CircleFourMeasurements
open Finset
open scoped Classical

def jump (a b : ℕ) := max a b-min a b

/-- Discrete layer-cake formula. Crossing any gap in a sorted palette
at most twice controls the total absolute cyclic variation. -/
theorem variation_of_cuts {α : Type*} (E : Finset α) (k : ℕ) (l h : α→ℕ)
    (left : ∀e∈E,l e<k) (right : ∀e∈E,h e<k)
    (cuts : ∀j<k-1,
      (E.filter (fun e => j∈Ico (min (l e) (h e)) (max (l e) (h e)))).card≤2) :
    (∑e∈E,jump (l e) (h e))≤2*(k-1) := by
  classical
  let W := range (k-1)
  let J (e : α) := Ico (min (l e) (h e)) (max (l e) (h e))
  have within (e : α) (he : e∈E) : J e⊆W := by
    intro j hj
    have lt := (mem_Ico.mp hj).2
    have stop := max_lt (left e he) (right e he)
    exact mem_range.mpr (by omega)
  have row (e : α) (he : e∈E) :
      jump (l e) (h e)=∑j∈W,if j∈J e then (1:ℕ) else 0 := by
    have eq : W.filter (fun j => j∈J e)=J e := by
      ext j
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨within e he h,h⟩⟩
    calc
      _=(J e).card := by simp [jump,J,Nat.card_Ico]
      _=∑_j∈W.filter (fun j => j∈J e),(1:ℕ) := by rw [eq]; simp
      _=_ := by rw [sum_filter]
  have column (j : ℕ) : (∑e∈E,if j∈J e then (1:ℕ) else 0) =
      (E.filter (fun e => j∈J e)).card := by
    calc
      _=∑_e∈E.filter (fun e => j∈J e),(1:ℕ) := by rw [sum_filter]
      _=_ := by simp
  calc
    _=∑e∈E,∑j∈W,if j∈J e then (1:ℕ) else 0 := sum_congr rfl row
    _=∑j∈W,∑e∈E,if j∈J e then (1:ℕ) else 0 := sum_comm
    _=∑j∈W,(E.filter (fun e => j∈J e)).card := sum_congr rfl (fun j _ => column j)
    _≤∑_j∈W,(2:ℕ) := sum_le_sum (fun j hj => cuts j (mem_range.mp hj))
    _=_ := by simp [W,Nat.mul_comm]

end Erdos132.CircleFourMeasurements
#print axioms Erdos132.CircleFourMeasurements.variation_of_cuts
