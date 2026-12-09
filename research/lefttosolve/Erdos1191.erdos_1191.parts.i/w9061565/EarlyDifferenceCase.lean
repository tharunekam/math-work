import EarlyDifferenceDensity

/-!
# Early Sidon Difference Case
-/

namespace EarlyDifferenceCase

open Set Filter RankPrefixStabilization EarlyDifferenceDensity

/-- A fixed Sidon set with no capped increasing enumeration has zero
registered critical lower limit. This individual-set form uses W69's
analytic passage from escaping dyadic ranks to the counting function. -/
theorem liminf_of_no_capped_enumeration (A : Set ℕ) (hinf : A.Infinite)
    (sid : IsSidon A) (none : ∀ (a : ℕ → ℕ), range a = A → ∀ D, ¬InfiniteRuler D a) :
    liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ Icc 1 x).ncard / (x:ℝ)^(1/2:ℝ) * Real.log x^(1/2:ℝ))) atTop = 0 := by
  let a := Nat.nth (fun n => n ∈ A)
  have ha : StrictMono a := Nat.nth_strictMono (p := fun n => n ∈ A) hinf
  have hA : range a = A := Nat.range_nth_of_infinite (p := fun n => n ∈ A) hinf
  have hs : IsSidon (range a) := hA.symm ▸ sid
  rw [← hA]
  apply W69Density.liminf_zero_of_escaping_dyadic_marks a ha
  intro d N _
  by_contra! hfail
  let D := max d (a (2^N))
  apply none a hA D
  refine ⟨ha,?_,?_⟩
  · intro i j u v h
    rcases hs _ ⟨i,rfl⟩ _ ⟨u,rfl⟩ _ ⟨j,rfl⟩ _ ⟨v,rfl⟩ h with q|q
    · exact Or.inl ⟨ha.injective q.1,ha.injective q.2⟩
    · exact Or.inr ⟨ha.injective q.1,ha.injective q.2⟩
  · intro k
    unfold cap
    by_cases hk : N ≤ k
    · have hb := hfail k hk
      have hp : ((2:ℕ)^k)^2 = 4^k := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
      rw [hp] at hb
      exact hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_succ k)))
    · have hv : a (2^k) ≤ D := (ha.monotone (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_ge hk))).trans (Nat.le_max_right _ _)
      exact hv.trans ((Nat.le_mul_of_pos_right _ (by omega : 0<k+1)).trans
        (Nat.le_mul_of_pos_right _ (by positivity : 0<(4:ℕ)^k)))

/-- Vanishing lower density of gaps with a representation ending before the
square of the gap suffices, even for a perfect difference set. -/
theorem liminf_zero_of_sparse_early_differences (A : Set ℕ) (hinf : A.Infinite) (sid : IsSidon A)
    (sparse : liminf (fun W : ℕ ↦ ENNReal.ofReal ((earlyCount A W:ℝ)/W)) atTop = 0) :
    liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ Icc 1 x).ncard / (x:ℝ)^(1/2:ℝ) * Real.log x^(1/2:ℝ))) atTop = 0 := by
  apply liminf_of_no_capped_enumeration A hinf sid
  intro a hr D h
  obtain ⟨N,hlarge⟩ := early_at_all_large_widths h
  let C := 3072*(D+1)
  have hC : (0:ℝ) < C := by dsimp [C]; positivity
  have hf : ∃ᶠ W : ℕ in atTop, ENNReal.ofReal ((earlyCount A W:ℝ)/W) <
      ENNReal.ofReal (1/(C:ℝ)) := by
    apply Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
    rw [sparse]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨W,hw,hsmall⟩ := Filter.frequently_atTop.mp hf (max 1 N)
  have pos : (0:ℝ) < W := by exact_mod_cast (show 0<W from (Nat.le_max_left 1 N).trans hw)
  have upper : ((earlyCount A W:ℝ)/W) < 1/(C:ℝ) := by
    by_contra! hn
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal hn)) hsmall
  have low := hlarge W ((Nat.le_max_right 1 N).trans hw)
  rw [hr] at low
  change W ≤ C*earlyCount A W at low
  have rr : (W:ℝ) ≤ (C:ℝ)*(earlyCount A W:ℝ) := by exact_mod_cast low
  have := (div_lt_div_iff₀ pos hC).mp upper
  nlinarith

end EarlyDifferenceCase
