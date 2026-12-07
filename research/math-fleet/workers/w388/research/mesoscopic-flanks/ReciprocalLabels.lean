prelude
import TwoArmCapacity

/-! Exact multiplicity of the prime labels in a cross-arm distance interval. -/

namespace W388Reciprocal

def label (h t p : Nat) : Bool :=
  decide (h / (2*p) < (h+t) / (2*p))

theorem witnessed_iff {h t p : Nat} (hp : 0 < p) :
    (∃ m, h < m*(2*p) ∧ m*(2*p) ≤ h+t) ↔
      h / (2*p) < (h+t) / (2*p) := by
  have hk : 0 < 2*p := by omega
  constructor
  · intro hw
    obtain ⟨m, hlo, hhi⟩ := hw
    exact Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hk).2 hlo)
      ((Nat.le_div_iff_mul_le hk).2 hhi)
  · intro hlt
    let m := h / (2*p) + 1
    have hm : h / (2*p) < m := Nat.lt_succ_self _
    have hm' : m ≤ (h+t) / (2*p) := hlt
    exact ⟨m, (Nat.div_lt_iff_lt_mul hk).1 hm,
      (Nat.le_div_iff_mul_le hk).1 hm'⟩

theorem floor_increment_le_one {h t p : Nat} (ht : t < 2*p) :
    (h+t) / (2*p) ≤ h / (2*p) + 1 := by
  have hk : 0 < 2*p := by omega
  calc
    (h+t)/(2*p) ≤ (h+2*p)/(2*p) := Nat.div_le_div_right (by omega)
    _ = h/(2*p)+1 := Nat.add_div_right _ hk

theorem countP_eq_sum_floor (h t : Nat) (rows : List Nat)
    (thin : ∀ p ∈ rows, t < 2*p) :
    rows.countP (label h t) =
      (rows.map (fun p => (h+t)/(2*p) - h/(2*p))).sum := by
  induction rows with
  | nil => simp
  | cons p ps ih =>
    have tail := ih (fun j hj => thin j (List.mem_cons_of_mem _ hj))
    have up := floor_increment_le_one (h:=h) (thin p (List.mem_cons_self ..))
    have down : h/(2*p) ≤ (h+t)/(2*p) := Nat.div_le_div_right (by omega)
    simp only [List.countP_cons, List.map_cons, List.sum_cons, tail]
    cases Classical.em (h/(2*p) < (h+t)/(2*p)) with
    | inl hlt => simp [label, hlt] <;> omega
    | inr hlt => simp [label, hlt] <;> omega

/-- A covered pair of short arms costs one row per site, with the precise
    reciprocal floor-sum as the possible saving. Rows may be composite. -/
theorem survivor_count_le_rows_add_floor_sum (left right rows : List Nat)
    (b : Nat → Nat) (h t : Nat)
    (ndL : left.Nodup) (ndR : right.Nodup)
    (cover : ∀ n ∈ left++right, ∃ q ∈ rows, n%q=b q%q)
    (odd : ∀ q∈rows, q%2=1)
    (same_parity : ∀ u∈left, ∀ v∈right, u%2=v%2)
    (band : ∀ u∈left, ∀ v∈right, h+1 ≤ v-u ∧ v-u ≤ h+t)
    (widthL : ∀ q∈rows, ∀ u∈left, ∀ v∈left, v-u<q)
    (widthR : ∀ q∈rows, ∀ u∈right, ∀ v∈right, v-u<q)
    (thin : ∀ q∈rows, t < 2*q) :
    left.length + right.length ≤ rows.length +
      (rows.map (fun p => (h+t)/(2*p) - h/(2*p))).sum := by
  rw [← countP_eq_sum_floor h t rows thin]
  apply TwoArmCapacity.survivor_count_le_rows_add_exceptional
    left right rows b (label h t) (h+1) (h+t) ndL ndR cover odd same_parity
    band widthL widthR
  intro q hq m hlo hhi
  have hqpos : 0 < q := by have := thin q hq; omega
  have heq : q*(2*m) = m*(2*q) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [heq] at hlo hhi
  exact decide_eq_true ((witnessed_iff hqpos).1 ⟨m, hlo, hhi⟩)

end W388Reciprocal

#print axioms W388Reciprocal.witnessed_iff
#print axioms W388Reciprocal.floor_increment_le_one
#print axioms W388Reciprocal.countP_eq_sum_floor
#print axioms W388Reciprocal.survivor_count_le_rows_add_floor_sum
