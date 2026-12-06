import Geometry

namespace Cage70.Geometry
open Finset Matrix Erdos64Cage35 Cage70.Excess

def pointCount {n : ℕ} (R : Fin n → Fin n → Bool) (x z : Fin n) : ℕ :=
  (univ.filter fun u => distant R x u ∧ R u z = true).card

def lineCount {n : ℕ} (R : Fin n → Fin n → Bool) (x z : Fin n) : ℕ :=
  (univ.filter fun l => R x l = true ∧ distant (fun l u => R u l) l z).card

private lemma pairSum {n : ℕ} (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ i, (if P i then (1 : ℤ) else 0) * (if Q i then 1 else 0)) =
      ((univ.filter (fun i => P i ∧ Q i)).card : ℤ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : P i <;> by_cases hq : Q i <;> simp [hp, hq]

theorem counts_equal {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) (x z : Fin n) :
    pointCount R x z = lineCount R x z := by
  have eq := congrArg (fun M : Square n => M x z) (distant_intertwines h)
  simp only [Matrix.mul_apply, distantMatrix, incidence, Matrix.of_apply] at eq
  rw [pairSum, pairSum] at eq
  exact_mod_cast eq

theorem root_with_distant_line {n : ℕ} {R : Fin n → Fin n → Bool}
    (h : ValidInc n R) {x z u : Fin n} (hu : distant R x u) (hz : R u z = true) :
    ∃ l, R x l = true ∧ distant (fun l v => R v l) l z := by
  have hp : 0 < pointCount R x z :=
    card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, hu, hz⟩⟩
  rw [counts_equal h] at hp
  rcases card_pos.mp hp with ⟨l, hl⟩
  exact ⟨l, (mem_filter.mp hl).2⟩

/-- Two points distant from x on one line prevent every root incident with x
from having a matching between its four distant points and four distant lines. -/
theorem nonmatching_root_of_collision {n : ℕ} {R : Fin n → Fin n → Bool}
    (h : ValidInc n R) {x z u v : Fin n} (huv : u ≠ v)
    (hu : distant R x u) (hv : distant R x v) (huz : R u z = true) (hvz : R v z = true) :
    ∃ l, R x l = true ∧ distant (fun l w => R w l) l z ∧ 2 ≤ pointCount R x z := by
  obtain ⟨l, hx, hl⟩ := root_with_distant_line h hu huz
  refine ⟨l, hx, hl, ?_⟩
  let s := univ.filter fun w => distant R x w ∧ R w z = true
  have sub : ({u,v} : Finset (Fin n)) ⊆ s := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | h'
    · exact mem_filter.mpr ⟨mem_univ _, hu, huz⟩
    · have hwv := Finset.mem_singleton.mp h'
      subst w
      exact mem_filter.mpr ⟨mem_univ _, hv, hvz⟩
  simpa [Finset.card_insert_of_notMem,huv,s,pointCount] using Finset.card_le_card sub

end Cage70.Geometry
#print axioms Cage70.Geometry.nonmatching_root_of_collision
