
namespace Fleet661

open Filter Asymptotics

/-- Independent color sizes in the same Euclidean minimum as Erdős 661. -/
noncomputable def unequalCrossMinimum (n m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
    A.card = n ∧ B.card = m ∧ Disjoint A B ∧ (Erdos661.crossDistanceSet A B).card = k}

theorem unequalCrossMinimum_diagonal (n : ℕ) : unequalCrossMinimum n n =
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) n := rfl

theorem unequalCrossMinimum_attained (n m : ℕ) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n ∧ B.card = m ∧
      Disjoint A B ∧ (Erdos661.crossDistanceSet A B).card = unequalCrossMinimum n m := by
  classical
  obtain ⟨P,hP⟩ := Infinite.exists_subset_card_eq (EuclideanSpace ℝ (Fin 2)) (n+m)
  obtain ⟨A,hAP,ha⟩ := Finset.exists_subset_card_eq (show n ≤ P.card by omega)
  have hb : (P \ A).card = m := by rw [Finset.card_sdiff_of_subset hAP]; omega
  exact Nat.sInf_mem (s := {k : ℕ | ∃ U V : Finset (EuclideanSpace ℝ (Fin 2)),
    U.card = n ∧ V.card = m ∧ Disjoint U V ∧ (Erdos661.crossDistanceSet U V).card = k})
    ⟨_, A, P \ A, ha, hb, Finset.disjoint_sdiff, rfl⟩

theorem unequalCrossMinimum_le_of_large_masks {n m : ℕ}
    {A B : Finset (EuclideanSpace ℝ (Fin 2))} (ha : n ≤ A.card) (hb : m ≤ B.card)
    (hd : Disjoint A B) :
    unequalCrossMinimum n m ≤ (Erdos661.crossDistanceSet A B).card := by
  classical
  obtain ⟨U,hUA,hu⟩ := Finset.exists_subset_card_eq ha
  obtain ⟨V,hVB,hv⟩ := Finset.exists_subset_card_eq hb
  have huv : Disjoint U V := Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp hd (hUA hx) (hVB hy)
  exact (Nat.sInf_le (s := {k : ℕ | ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
    A.card = n ∧ B.card = m ∧ Disjoint A B ∧ (Erdos661.crossDistanceSet A B).card = k})
    ⟨U,V,hu,hv,huv,rfl⟩).trans (Finset.card_le_card (crossDistanceSet_mono hUA hVB))

/-- For every prescribed smaller color of size m(n)=o(n), the exact two-color
minimum is little-o of the classical scale measured at the larger color. -/
theorem unequalCrossMinimum_isLittleO_of_small_side (m : ℕ → ℕ)
    (hm : (fun n : ℕ => (m n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ))) :
    (fun n : ℕ => (unequalCrossMinimum n (m n) : ℝ))
        =o[atTop] (fun n : ℕ => (n:ℝ)/(Real.log (n:ℝ)).sqrt) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  obtain ⟨H,hH,hw⟩ := unequal_planar_masks_fixed_imbalance ε hε
  have hHR : (0:ℝ) < H := by exact_mod_cast hH
  have hmH := hm.def (show 0 < (1:ℝ)/(H:ℝ) by positivity)
  filter_upwards [hw,hmH] with n hcfg hsmall
  obtain ⟨A,B,ha,hb,hd,hk⟩ := hcfg
  have hmr : (m n : ℝ) ≤ (n:ℝ)/(H:ℝ) := by
    calc
      (m n : ℝ) ≤ (1/(H:ℝ))*(n:ℝ) := by
        simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hsmall
      _ = _ := by ring
  have hmul : m n * H ≤ n := by exact_mod_cast (le_div_iff₀ hHR).mp hmr
  have hsub : m n ≤ n/H := (Nat.le_div_iff_mul_le hH).mpr hmul
  have hcard := unequalCrossMinimum_le_of_large_masks (n := n) (m := m n)
    ha.ge (hsub.trans hb.ge) hd
  change ‖(unequalCrossMinimum n (m n):ℝ)‖ ≤ ε*‖(n:ℝ)/(Real.log (n:ℝ)).sqrt‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
  exact (show (unequalCrossMinimum n (m n):ℝ) ≤ ((Erdos661.crossDistanceSet A B).card:ℝ)
    by exact_mod_cast hcard).trans hk

end Fleet661
