import CoreCircle

/-! Quantitative projection to the eight core classes. The zero-defect
construction in the canonical Vega reduction is the precursor (blob
4c5c8c5c994e1c1a767c8e012a70e73ef8773292). Here edges failing to map to
edges are allowed, and charged their ordered mass. -/

namespace W160DefectTransfer

open W160CoreCircle W160VegaRounding

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

noncomputable def push (φ : A → B) (w : A → ℝ) (b : B) : ℝ :=
  ∑ x, if φ x = b then w x else 0

theorem weighted_push (φ : A → B) (w : A → ℝ) (g : B → ℝ) :
    (∑ x, g (φ x)*w x) = ∑ b, g b * push φ w b := by
  calc
    _ = ∑ x, ∑ b, if φ x = b then g b * w x else 0 := by simp
    _ = ∑ b, ∑ x, if φ x = b then g b * w x else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [push, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : φ x = b <;> simp [h]

theorem push_total (φ : A → B) (f : A → ℝ) : (∑ b, push φ f b) = ∑ x, f x := by
  simpa only [one_mul] using (weighted_push φ f (fun _ => 1)).symm

theorem pull_energy (φ : A → B) (R : B → B → Prop) [DecidableRel R] (s : A → ℝ) :
    (∑ x, ∑ y, if R (φ x) (φ y) then s x*s y else 0) =
    W160RobustHalf.energy R (push φ s) := by
  have hinner (x : A) : (∑ y, if R (φ x) (φ y) then s x*s y else 0) =
      ∑ b, if R (φ x) b then s x * push φ s b else 0 := by
    simpa only [ite_mul, zero_mul] using
      weighted_push φ s (fun b => if R (φ x) b then s x else 0)
  simp_rw [hinner]
  rw [Finset.sum_comm]
  unfold W160RobustHalf.energy
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simpa only [ite_mul, zero_mul, mul_comm (push φ s b)] using
    weighted_push φ s (fun a => if R a b then push φ s b else 0)

theorem lift_capacity (φ : A → B) (w : A → ℝ) (t : B → ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : ∀ b, 0 ≤ t b ∧ t b ≤ push φ w b) :
    ∃ s : A → ℝ, (∀ x, 0 ≤ s x ∧ s x ≤ w x) ∧ push φ s = t := by
  let k (b : B) := t b / push φ w b
  have hW (b : B) : 0 ≤ push φ w b := by
    apply Finset.sum_nonneg
    intro x _
    split <;> first | exact hw x | rfl
  have hk (b : B) : 0 ≤ k b ∧ k b ≤ 1 := by
    refine ⟨div_nonneg (ht b).1 (hW b), ?_⟩
    by_cases h : push φ w b = 0
    · simp [k, h]
    · exact (div_le_one (lt_of_le_of_ne (hW b) (Ne.symm h))).mpr (ht b).2
  refine ⟨fun x => k (φ x)*w x, ?_, ?_⟩
  · intro x
    exact ⟨mul_nonneg (hk _).1 (hw x), mul_le_of_le_one_left (hw x) (hk _).2⟩
  · funext b
    have hfactor : push φ (fun x => k (φ x)*w x) b = k b * push φ w b := by
      unfold push
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : φ x = b <;> simp [h]
    rw [hfactor]
    by_cases h : push φ w b = 0
    · have ht0 := le_antisymm ((ht b).2.trans h.le) (ht b).1
      simp [h, ht0]
    · exact div_mul_cancel₀ _ h

theorem energy_with_defect
    (S : A → A → Prop) [DecidableRel S] (R : B → B → Prop) [DecidableRel R]
    (φ : A → B) (s w : A → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ w x) :
    W160RobustHalf.energy S s ≤ W160RobustHalf.energy R (push φ s) +
      (∑ x, ∑ y, if S x y ∧ ¬R (φ x) (φ y) then w x*w y else 0) := by
  rw [← pull_energy]
  unfold W160RobustHalf.energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  by_cases hS : S x y <;> by_cases hR : R (φ x) (φ y) <;> simp [hS,hR]
  all_goals first
    | exact mul_le_mul (hs x).2 (hs y).2 (hs y).1 ((hs x).1.trans (hs x).2)
    | exact mul_nonneg (hs x).1 (hs y).1


def coreRel (i j : C) : Prop := adj (Sum.inl i) (Sum.inl j)

instance : DecidableRel coreRel := fun i j => inferInstanceAs (Decidable (adj (Sum.inl i) (Sum.inl j)))

theorem core_sum (f : C → ℝ) : (∑ i, f i) = total f := by
  norm_num [Fin.sum_univ_succ, total] <;> ring <;> rfl

theorem core_energy (f : C → ℝ) :
    W160RobustHalf.energy coreRel f = energy (embed f) := by
  simp [W160RobustHalf.energy, energy, Fintype.sum_sum_type, coreRel, embed] <;> rfl

theorem projected_sparse_mask (φ : V → C) (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (htotal : (∑ z, w z) = 1) (u : ℝ) (hu : 0 ≤ u)
    (hlow : ∀ i, u ≤ bary (push φ w) i)
    (hdef : (∑ x, ∑ y, if adj x y ∧ ¬coreRel (φ x) (φ y) then w x*w y else 0)
      ≤ (u+6*u^2)/25) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1/2 ∧ 1/2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * energy (choose w I j) ≤ 1 := by
  have hp : total (push φ w) = 1 := by rw [← core_sum, push_total, htotal]
  obtain ⟨t, ht, hm, he⟩ := core_half (bary (push φ w)) u hu hlow (total_bary _ hp)
  let f : C → ℝ := fun i => t (Sum.inl i)
  have hf : embed f = t := by
    funext z
    cases z with
    | inl i => rfl
    | inr i => exact le_antisymm (ht (Sum.inr i)).1 (ht (Sum.inr i)).2
  have hb (i : C) : 0 ≤ f i ∧ f i ≤ push φ w i := by
    refine ⟨(ht (Sum.inl i)).1, ?_⟩
    have h := (ht (Sum.inl i)).2
    change f i ≤ cap (bary (push φ w)) i / 10 at h
    rwa [cap_bary _ hp] at h
  obtain ⟨s, hs, hpush⟩ := lift_capacity φ w f hw hb
  apply mask_of_half w s hs
  · rw [← push_total φ s, hpush]
    rw [← hf] at hm
    simpa [Fintype.sum_sum_type, embed] using hm
  · have h := energy_with_defect adj coreRel φ s w hs
    rw [hpush, core_energy, hf] at h
    change energy s ≤ energy t + _ at h
    linarith only [h, he, hdef]

/-- Two maps preserving all core edges. Exactly four unordered crown edges
per map can contribute extra energy. -/
def fold (reverse : Bool) : V → C
  | .inl p => p
  | .inr t =>
    match t.val with
    | 0 => 5
    | 1 => 0
    | 2 => if reverse then 3 else 2
    | 3 => 5
    | 4 => 0
    | 5 => if reverse then 2 else 3
    | 6 => if reverse then 0 else 5
    | _ => if reverse then 5 else 0

def defects (reverse : Bool) (w : V → ℝ) : ℝ :=
  if reverse then 2*(w (R 2)*w (R 3) + w (R 3)*w (R 7) +
    w (R 4)*w (R 5) + w (R 4)*w (R 6))
  else 2*(w (R 0)*w (R 5) + w (R 0)*w (R 6) +
    w (R 1)*w (R 2) + w (R 1)*w (R 7))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem four_defects (reverse : Bool) (w : V → ℝ) :
    (∑ x, ∑ y, if adj x y ∧ ¬coreRel (fold reverse x) (fold reverse y)
      then w x*w y else 0) = defects reverse w := by
  cases reverse <;> simp only [sum_V] <;>
    norm_num [fold, coreRel, adj, defects, Fin.ext_iff] <;> ring

theorem four_defect_sparse_mask (reverse : Bool) (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hn : (∑ z, w z) = 1) (u : ℝ) (hu : 0 ≤ u)
    (hlow : ∀ i, u ≤ bary (push (fold reverse) w) i)
    (hdef : defects reverse w ≤ (u+6*u^2)/25) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1/2 ∧ 1/2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * energy (choose w I j) ≤ 1 := by
  apply projected_sparse_mask (fold reverse) w hw hn u hu hlow
  simpa only [four_defects] using hdef

end W160DefectTransfer
