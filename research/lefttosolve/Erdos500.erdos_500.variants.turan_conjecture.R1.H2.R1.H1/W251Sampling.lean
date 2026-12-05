import Mathlib

/-! # Sampling ordered vertices with and without replacement -/

open scoped BigOperators

namespace W251Sampling

private def forget (k n : ℕ) : (Fin k ↪ Fin n) ↪ (Fin k → Fin n) where
  toFun e := e
  inj' := by
    intro e f h
    apply Function.Embedding.ext
    intro i
    exact congrFun h i

/-- The ordered samples of distinct vertices. -/
noncomputable def injectiveMaps (k n : ℕ) : Finset (Fin k → Fin n) :=
  Finset.univ.map (forget k n)

@[simp] theorem mem_injectiveMaps {k n : ℕ} {f : Fin k → Fin n} :
    f ∈ injectiveMaps k n ↔ Function.Injective f := by
  classical
  constructor
  · intro hf
    obtain ⟨e, _, he⟩ := Finset.mem_map.mp hf
    change (e : Fin k → Fin n) = f at he
    rw [← he]
    exact e.injective
  · intro h
    exact Finset.mem_map.mpr ⟨⟨f, h⟩, Finset.mem_univ _, rfl⟩

@[simp] theorem card_injectiveMaps (k n : ℕ) :
    (injectiveMaps k n).card = n.descFactorial k := by
  simp [injectiveMaps, Fintype.card_embedding_eq]

private theorem pow_le_desc_add (n t : ℕ) :
    n ^ (t + 1) ≤ n.descFactorial (t + 1) + (t + 1).choose 2 * n ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hs : n ≤ (n - (t + 1)) + (t + 1) := by omega
    have hD : n * n.descFactorial (t + 1) ≤
        (n - (t + 1)) * n.descFactorial (t + 1) + (t + 1) * n ^ (t + 1) := by
      calc
        _ ≤ ((n - (t + 1)) + (t + 1)) * n.descFactorial (t + 1) :=
          Nat.mul_le_mul_right _ hs
        _ = (n - (t + 1)) * n.descFactorial (t + 1) +
            (t + 1) * n.descFactorial (t + 1) := by rw [Nat.add_mul]
        _ ≤ _ := Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n (t + 1))) _
    have hchoose : (t + 1 + 1).choose 2 = (t + 1) + (t + 1).choose 2 := by
      rw [Nat.choose_succ_succ' (t + 1) 1, Nat.choose_one_right]
    calc
      n ^ ((t + 1) + 1) = n ^ (t + 1) * n := pow_succ _ _
      _ ≤ (n.descFactorial (t + 1) + (t + 1).choose 2 * n ^ t) * n :=
        Nat.mul_le_mul_right n ih
      _ = n * n.descFactorial (t + 1) + (t + 1).choose 2 * n ^ (t + 1) := by
        rw [pow_succ n t]
        ring
      _ ≤ ((n - (t + 1)) * n.descFactorial (t + 1) + (t + 1) * n ^ (t + 1)) +
          (t + 1).choose 2 * n ^ (t + 1) := Nat.add_le_add_right hD _
      _ = n.descFactorial ((t + 1) + 1) + ((t + 1) + 1).choose 2 * n ^ (t + 1) := by
        rw [Nat.descFactorial_succ n (t + 1), hchoose]
        ring

/-- At most one pair's worth of the ordered tuples is lost per pair of positions. -/
theorem card_collisions_le (k n : ℕ) :
    (Finset.univ \ injectiveMaps k n).card ≤ k.choose 2 * n ^ (k - 1) := by
  classical
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_injectiveMaps]
  cases k with
  | zero => simp
  | succ t =>
    have h := pow_le_desc_add n t
    simp only [Nat.succ_sub_one]
    omega

/-- Deleting tuples with repeated vertices changes a sum of weights in [0,1]
by at most the number of ordered tuples in the collision bound. -/
theorem sum_sub_injective_le (k n : ℕ) (w : (Fin k → Fin n) → ℝ)
    (hw : ∀ f, 0 ≤ w f ∧ w f ≤ 1) :
    |(∑ f, w f) - ∑ f ∈ injectiveMaps k n, w f| ≤
      (k.choose 2 : ℝ) * (n : ℝ) ^ (k - 1) := by
  classical
  let bad := Finset.univ \ injectiveMaps k n
  have split : (∑ f ∈ bad, w f) + (∑ f ∈ injectiveMaps k n, w f) = ∑ f, w f :=
    Finset.sum_sdiff (Finset.subset_univ _)
  have hnonneg : 0 ≤ ∑ f ∈ bad, w f := Finset.sum_nonneg (fun f _ => (hw f).1)
  have hcard : (∑ f ∈ bad, w f) ≤ (bad.card : ℝ) := by
    calc
      _ ≤ ∑ _f ∈ bad, (1 : ℝ) := Finset.sum_le_sum (fun f _ => (hw f).2)
      _ = _ := by simp
  have hcoll : (bad.card : ℝ) ≤ (k.choose 2 : ℝ) * (n : ℝ) ^ (k - 1) := by
    exact_mod_cast card_collisions_le k n
  rw [show (∑ f, w f) - ∑ f ∈ injectiveMaps k n, w f = ∑ f ∈ bad, w f by linarith,
    abs_of_nonneg hnonneg]
  exact hcard.trans hcoll

private theorem average_mixture_error (G B D C : ℝ)
    (hD : 0 < D) (hC : 0 ≤ C) (hG : 0 ≤ G) (hGD : G ≤ D)
    (hB : 0 ≤ B) (hBC : B ≤ C) :
    |(B + G) / (C + D) - G / D| ≤ C / (C + D) := by
  have hT : 0 < C + D := by linarith
  have hq0 : 0 ≤ G / D := div_nonneg hG hD.le
  have hq1 : G / D ≤ 1 := (div_le_iff₀ hD).2 (by simpa using hGD)
  have hh : (B + G) / (C + D) - G / D = (B - G / D * C) / (C + D) := by
    field_simp [ne_of_gt hD, ne_of_gt hT]
    ring
  rw [hh, abs_div, abs_of_pos hT]
  apply div_le_div_of_nonneg_right _ hT.le
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hq1 hC]
  · linarith [mul_nonneg hq0 hC]

private theorem sum_le_card {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw : ∀ x, w x ≤ 1) : (∑ x ∈ s, w x) ≤ (s.card : ℝ) := by
  calc
    _ ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun x _ => hw x)
    _ = _ := by simp

/-- The uniform averages over an entire population and a nonempty subpopulation
differ by at most the fraction removed for any statistic in [0,1]. -/
theorem average_restriction_error {α : Type*} [DecidableEq α] (s t : Finset α)
    (hst : s ⊆ t) (hs : 0 < s.card) (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    |(∑ x ∈ t, w x) / t.card - (∑ x ∈ s, w x) / s.card| ≤
      ((t \ s).card : ℝ) / t.card := by
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast hs
  have hsplit : (∑ x ∈ t \ s, w x) + (∑ x ∈ s, w x) = ∑ x ∈ t, w x :=
    Finset.sum_sdiff hst
  have hcard : ((t \ s).card : ℝ) + (s.card : ℝ) = (t.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
  rw [← hsplit, ← hcard]
  exact average_mixture_error _ _ _ _ hs' (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun x _ => (hw x).1) (sum_le_card _ _ fun x => (hw x).2)
    (Finset.sum_nonneg fun x _ => (hw x).1) (sum_le_card _ _ fun x => (hw x).2)

/-- With and without replacement have expectations differing by at most
`k.choose 2 / n` when the host admits an injective k-tuple. -/
theorem average_injective_error (k n : ℕ) (hk : k ≤ n) (hn : 0 < n)
    (w : (Fin k → Fin n) → ℝ) (hw : ∀ f, 0 ≤ w f ∧ w f ≤ 1) :
    |(∑ f, w f) / (n : ℝ) ^ k -
        (∑ f ∈ injectiveMaps k n, w f) / (n.descFactorial k : ℝ)| ≤
      (k.choose 2 : ℝ) / n := by
  classical
  have hpos : 0 < (injectiveMaps k n).card := by
    rw [card_injectiveMaps]
    exact Nat.descFactorial_pos.mpr hk
  have havg := average_restriction_error (injectiveMaps k n) Finset.univ
    (Finset.subset_univ _) hpos w hw
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    card_injectiveMaps] at havg
  apply havg.trans
  have hcount : ((Finset.univ \ injectiveMaps k n).card : ℝ) ≤
      (k.choose 2 : ℝ) * (n : ℝ) ^ (k - 1) := by exact_mod_cast card_collisions_le k n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ((k.choose 2 : ℝ) * (n : ℝ) ^ (k - 1)) / (n : ℝ) ^ k :=
      div_le_div_of_nonneg_right hcount (pow_nonneg hn'.le _)
    _ = _ := by
      cases k with
      | zero => simp
      | succ t =>
        simp only [Nat.succ_sub_one, pow_succ]
        field_simp [ne_of_gt hn']

/-- Average a statistic over independent, ordered extensions of a fixed root.
Each vertex is sampled with replacement. -/
noncomputable def extensionAverage (k n : ℕ) (f : (Fin k → Fin n) → ℝ) : ℝ :=
  (∑ x, f x) / (n : ℝ) ^ k

/-- Given the root, left and right extensions run through a Cartesian product.
The average of a product factors, including when some of the spaces are empty. -/
theorem independent_extensions {ρ : Type*} (r : ρ) (a b n : ℕ)
    (f : ρ → (Fin a → Fin n) → ℝ) (g : ρ → (Fin b → Fin n) → ℝ) :
    extensionAverage a n (fun x => extensionAverage b n (fun y => f r x * g r y)) =
      extensionAverage a n (f r) * extensionAverage b n (g r) := by
  unfold extensionAverage
  simp_rw [← Finset.mul_sum]
  simp only [div_eq_mul_inv, mul_assoc]
  rw [← Finset.sum_mul]
  ring

/-- A product of two independent extensions with the same real statistic has
nonnegative average at every root, with no sign assumption on the statistic. -/
theorem independent_square_nonneg {ρ : Type*} (r : ρ) (k n : ℕ)
    (f : ρ → (Fin k → Fin n) → ℝ) :
    0 ≤ extensionAverage k n (fun x =>
      extensionAverage k n (fun y => f r x * f r y)) := by
  rw [independent_extensions r k k n f f]
  exact mul_self_nonneg _

/-- Splitting a single ordered sample into contiguous blocks is precisely
iterated sampling. -/
theorem extensionAverage_append (a b n : ℕ) (h : (Fin (a + b) → Fin n) → ℝ) :
    extensionAverage (a + b) n h =
      extensionAverage a n (fun x => extensionAverage b n (fun y => h (Fin.append x y))) := by
  classical
  have he := (Fin.appendEquiv (α := Fin n) a b).sum_comp h
  rw [Fintype.sum_prod_type] at he
  change (∑ x : Fin a → Fin n, ∑ y : Fin b → Fin n, h (Fin.append x y)) = _ at he
  unfold extensionAverage
  rw [← he, pow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [← Finset.sum_mul]
  ring

private theorem normalize_weight_sum {α : Type*} (s : Finset α) (w : α → ℝ)
    (L U : ℝ) (hLU : L < U) (hs : 0 < s.card) :
    (∑ x ∈ s, (w x - L) / (U - L)) / s.card =
      ((∑ x ∈ s, w x) / s.card - L) / (U - L) := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hs' : 0 < (s.card : ℝ) := by exact_mod_cast hs
  field_simp [ne_of_gt hs', ne_of_gt (sub_pos.mpr hLU)]

/-- Signed statistics, such as the coefficients of a flag certificate, incur
the collision error times the width of any enclosing interval. -/
theorem bounded_average_injective_error (k n : ℕ) (hk : k ≤ n) (hn : 0 < n)
    (w : (Fin k → Fin n) → ℝ) (L U : ℝ) (hLU : L < U)
    (hw : ∀ f, L ≤ w f ∧ w f ≤ U) :
    |extensionAverage k n w -
        (∑ f ∈ injectiveMaps k n, w f) / (n.descFactorial k : ℝ)| ≤
      (U - L) * ((k.choose 2 : ℝ) / n) := by
  classical
  have hpos := sub_pos.mpr hLU
  have hw' (f : Fin k → Fin n) : 0 ≤ (w f - L) / (U - L) ∧ (w f - L) / (U - L) ≤ 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hw f).1) hpos.le,
      (div_le_iff₀ hpos).2 (by linarith [(hw f).2])⟩
  have ha := average_injective_error k n hk hn (fun f => (w f - L) / (U - L)) hw'
  have hcardT : 0 < (Finset.univ : Finset (Fin k → Fin n)).card := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact pow_pos hn _
  have hcardS : 0 < (injectiveMaps k n).card := by
    rw [card_injectiveMaps]
    exact Nat.descFactorial_pos.mpr hk
  have hT := normalize_weight_sum Finset.univ w L U hLU hcardT
  have hS := normalize_weight_sum (injectiveMaps k n) w L U hLU hcardS
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hT
  rw [card_injectiveMaps] at hS
  rw [hT, hS, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hpos] at ha
  unfold extensionAverage
  simpa [mul_comm] using (div_le_iff₀ hpos).1 ha

end W251Sampling
