import Mathlib

/-! Translate the compressed integer selector table into the real ordered-edge cost.
Compose this source after W160NinePacket and W160Interpolation. -/
namespace W160NineMeaning
open scoped BigOperators
open W160NinePacket
abbrev V := Fin 9

def rel (x y : V) : Prop := (neighbors[x.val]!).testBit y.val = true
instance (x y : V) : Decidable (rel x y) := inferInstanceAs (Decidable (_ = true))

theorem rel_symm : ∀ x y : V, rel x y ↔ rel y x := by decide +kernel

noncomputable def half (k : ℕ) (x : V) : ℝ := (digit (bank[k]!).1 x.val : ℝ) / 480
noncomputable def mass (weights : Array ℕ) (i x : V) : ℝ := (digit weights[i.val]! x.val : ℝ) / 480

theorem at9_sum (f : ℕ → ℕ) : at9 f = ∑ i : V, f i.val := by
  simp [at9, Fin.sum_univ_succ, Nat.add_assoc]

theorem bank_facts (k : ℕ) (h : bankOK k = true) :
    (∑ i : V, digit (bank[k]!).1 i.val) = 240 ∧
    ∀ i : V, digit (bank[k]!).2 i.val = neighbor (bank[k]!).1 i.val := by
  simp only [bankOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨(at9_sum _).symm.trans h.1, fun i => h.2 _ i.isLt⟩

theorem half_mass (k : ℕ) (h : bankOK k = true) : (∑ x : V, half k x) = 1 / 2 := by
  have hsum : (∑ x : V, (digit (bank[k]!).1 x.val : ℝ)) = 240 := by
    exact_mod_cast (bank_facts k h).1
  simp only [half, div_eq_mul_inv, ← Finset.sum_mul, hsum]
  norm_num

theorem integer_cross (k l : ℕ) (h : bankOK l = true) :
    cross k l = ∑ x : V, ∑ y : V, if rel x y then
      digit (bank[k]!).1 x.val * digit (bank[l]!).1 y.val else 0 := by
  rw [cross, at9_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [(bank_facts l h).2 x, neighbor, at9_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  cases hxy : (neighbors[x.val]!).testBit y.val <;> simp [rel, hxy]

theorem cross_symm (k l : ℕ) (hk : bankOK k = true) (hl : bankOK l = true) :
    cross k l = cross l k := by
  rw [integer_cross k l hl, integer_cross l k hk, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [propext (rel_symm y x), Nat.mul_comm]

theorem real_cross (k l : ℕ) (hl : bankOK l = true) :
    W160Interpolation.edge rel (half k) (half l) = (cross k l : ℝ) / 230400 := by
  rw [integer_cross k l hl]
  unfold W160Interpolation.edge
  push_cast
  simp only [div_eq_mul_inv, Finset.sum_mul, half]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : rel x y <;> simp [hxy, half] <;> ring

theorem policy_facts (weights : Array ℕ) (p : ℕ × ℕ) (hp : policyOK weights p = true) :
    0 < p.1 ∧ ∀ i : V, selected p.2 i.val < bank.size ∧
    ∀ x : V, 0 ≤ half (selected p.2 i.val) x ∧
      half (selected p.2 i.val) x ≤ mass weights i x := by
  simp only [policyOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hp
  refine ⟨hp.1, fun i => ⟨(hp.2 i.val i.isLt).1, fun x => ?_⟩⟩
  constructor
  · unfold half
    positivity
  · unfold half mass
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 480)
    exact_mod_cast (hp.2 i.val i.isLt).2 x.val x.isLt

/-- Convert the tail-recursive machine sum to the finite sum used by the real theorem. -/
theorem fold_sum {A : Type*} (f : A → ℕ) (L : List A) (initial : ℕ) :
    L.foldl (fun n x => n + f x) initial = initial + ∑ i : Fin L.length, f (L.get i) := by
  induction L generalizing initial with
  | nil => simp
  | cons a l ih => simp [List.foldl, ih, Fin.sum_univ_succ, Nat.add_assoc]

end W160NineMeaning
