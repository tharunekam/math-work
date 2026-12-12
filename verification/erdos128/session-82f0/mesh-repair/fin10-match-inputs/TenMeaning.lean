import TenPacket
import Interpolation

/-! Translate the compressed integer selector table into the real ordered-edge cost.
Compose this source after W160TenPacket and W160Interpolation. -/
namespace W160TenMeaning
open scoped BigOperators
open W160TenPacket
variable [Catalogue]
abbrev V := Fin 10

def rel (x y : V) : Prop := (neighbors[x.val]!).testBit y.val = true
instance (x y : V) : Decidable (rel x y) := inferInstanceAs (Decidable ((neighbors[x.val]!).testBit y.val = true))

theorem rel_symm : ∀ x y : V, rel x y ↔ rel y x := by decide +kernel

noncomputable def half (k : ℕ) (x : V) : ℝ := (digit (bank[k]!).1 x.val : ℝ) / 15360
noncomputable def mass (weights : Array ℕ) (i x : V) : ℝ := (digit weights[i.val]! x.val : ℝ) / 15360

theorem at10_sum (f : ℕ → ℕ) : at10 f = ∑ i : V, f i.val := by
  simp [at10, Fin.sum_univ_succ, Nat.add_assoc]

theorem bank_facts (k : ℕ) (h : bankOK k = true) :
    (∑ i : V, digit (bank[k]!).1 i.val) = 7680 ∧
    ∀ i : V, digit (bank[k]!).2 i.val = neighbor (bank[k]!).1 i.val := by
  simp only [bankOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨(at10_sum _).symm.trans h.1, fun i => h.2 _ i.isLt⟩

theorem half_mass (k : ℕ) (h : bankOK k = true) : (∑ x : V, half k x) = 1 / 2 := by
  have hsum : (∑ x : V, (digit (bank[k]!).1 x.val : ℝ)) = 7680 := by
    exact_mod_cast (bank_facts k h).1
  simp only [half, div_eq_mul_inv, ← Finset.sum_mul, hsum]
  norm_num

theorem integer_cross (k l : ℕ) (h : bankOK l = true) :
    cross k l = ∑ x : V, ∑ y : V, if rel x y then
      digit (bank[k]!).1 x.val * digit (bank[l]!).1 y.val else 0 := by
  rw [cross, at10_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [(bank_facts l h).2 x, neighbor, at10_sum, Finset.mul_sum]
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
  by_cases hxy : rel x y
  · simp [hxy, (rel_symm x y).mp hxy, Nat.mul_comm]
  · have hyx : ¬ rel y x := fun he => hxy ((rel_symm y x).mp he)
    simp [hxy, hyx]

theorem real_cross (k l : ℕ) (hl : bankOK l = true) :
    W160Interpolation.edge rel (half k) (half l) = (cross k l : ℝ) / 235929600 := by
  rw [integer_cross k l hl]
  unfold W160Interpolation.edge
  push_cast
  simp only [div_eq_mul_inv, Finset.sum_mul, half]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : rel x y <;> simp [hxy]
  all_goals ring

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
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 15360)
    exact_mod_cast (hp.2 i.val i.isLt).2 x.val x.isLt

/-- Convert the tail-recursive machine sum to the finite sum used by the real theorem. -/
theorem fold_sum {A : Type*} (f : A → ℕ) (L : List A) (initial : ℕ) :
    L.foldl (fun n x => n + f x) initial = initial + ∑ i : Fin L.length, f (L.get i) := by
  induction L generalizing initial with
  | nil => simp
  | cons a l ih => simp [List.foldl, ih, Fin.sum_univ_succ, Nat.add_assoc]

/-- A verified packet leaf gives an actual half at every barycentric combination of its capacities. -/
theorem decoded_leaf (weights : Array ℕ) (policies : List (ℕ × ℕ))
    (hb : ∀ k, k < bank.size → bankOK k = true) (h : leafOK weights policies = true)
    (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) (hasum : (∑ i, a i) = 1) :
    ∃ t : V → ℝ, (∀ x, 0 ≤ t x ∧ t x ≤ W160Interpolation.mix a (mass weights) x) ∧
      (∑ x, t x) = 1/2 ∧ W160Interpolation.edge rel t t ≤ 1/25 := by
  let P := Fin policies.length
  let n (p : P) := (policies.get p).1
  let k (p : P) (i : V) := selected (policies.get p).2 i.val
  let total : ℕ := ∑ p : P, n p
  simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  have htotal : 0 < total := by
    simpa only [fold_sum, zero_add] using h.1.1
  have hlen : 0 < policies.length := by
    cases policies with
    | nil => simp at h
    | cons _ _ => simp
  let _ : Nonempty P := ⟨⟨0,hlen⟩⟩
  have pf (p : P) := policy_facts weights (policies.get p) (h.1.2 _ (List.get_mem _ _))
  have valid (p : P) (i : V) := hb (k p i) ((pf p).2 i).1
  have ht : (0 : ℝ) < total := by exact_mod_cast htotal
  have lower (i j : V) (hij : i.val ≤ j.val) :
      25 * (∑ p : P, n p * cross (k p i) (k p j)) ≤ 235929600 * total := by
    have hoff : j.val - i.val < 10 - i.val := by omega
    have raw := h.2 i.val i.isLt (j.val-i.val) hoff
    have eqj : i.val + (j.val-i.val) = j.val := by omega
    simpa only [eqj, fold_sum, zero_add] using raw
  have costs (i j : V) :
      25 * (∑ p : P, n p * cross (k p i) (k p j)) ≤ 235929600 * total := by
    rcases le_total i.val j.val with hij | hji
    · exact lower i j hij
    · have sw (p : P) := cross_symm (k p i) (k p j) (valid p i) (valid p j)
      simp_rw [sw]
      exact lower j i hji
  let b (p : P) : ℝ := n p / (total : ℝ)
  apply W160Interpolation.simplex_half rel (mass weights) (fun p i => half (k p i))
    a ha hasum b
  · intro p
    exact div_pos (by exact_mod_cast (pf p).1) ht
  · change (∑ p : P, (n p : ℝ) / (total : ℝ)) = 1
    have he : (∑ p : P, (n p : ℝ)) = (total : ℝ) := by exact_mod_cast (rfl : (∑ p : P, n p) = total)
    simp only [div_eq_mul_inv, ← Finset.sum_mul, he]
    exact mul_inv_cancel₀ (ne_of_gt ht)
  · intro p i x
    exact ((pf p).2 i).2 x
  · intro p i
    exact half_mass _ (valid p i)
  · intro i j
    let u : ℕ := ∑ p : P, n p * cross (k p i) (k p j)
    have hc : (25 : ℝ) * u ≤ 235929600 * (total : ℝ) := by exact_mod_cast costs i j
    calc
      _ = (u : ℝ) / 235929600 / (total : ℝ) := by
        simp_rw [fun p => real_cross (k p i) (k p j) (valid p j)]
        simp only [b, u, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 1/25 := by
        apply (div_le_iff₀ ht).2
        linarith

end W160TenMeaning
