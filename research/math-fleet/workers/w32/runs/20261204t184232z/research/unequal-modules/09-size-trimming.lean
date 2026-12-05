namespace Fleet661

/-- Thin two disjoint plane configurations independently to exact cardinalities. -/
theorem exists_plane_colors_of_card_le
    {A B : Finset (EuclideanSpace ℝ (Fin 2))} {n m : ℕ} {z : ℝ}
    (hA : n ≤ A.card) (hB : m ≤ B.card) (hAB : Disjoint A B)
    (hz : ((Erdos661.crossDistanceSet A B).card : ℝ) ≤ z) :
    ∃ U V : Finset (EuclideanSpace ℝ (Fin 2)),
      U.card = n ∧ V.card = m ∧ Disjoint U V ∧
      ((Erdos661.crossDistanceSet U V).card : ℝ) ≤ z := by
  classical
  obtain ⟨U, hUA, hU⟩ := Finset.exists_subset_card_eq hA
  obtain ⟨V, hVB, hV⟩ := Finset.exists_subset_card_eq hB
  have hUV : Disjoint U V := Finset.disjoint_left.mpr fun _ hu hv =>
    Finset.disjoint_left.mp hAB (hUA hu) (hVB hv)
  have hc : (Erdos661.crossDistanceSet U V).card ≤ (Erdos661.crossDistanceSet A B).card :=
    Finset.card_le_card (crossDistanceSet_mono hUA hVB)
  exact ⟨U,V,hU,hV,hUV,(show ((Erdos661.crossDistanceSet U V).card : ℝ) ≤
    ((Erdos661.crossDistanceSet A B).card : ℝ) by exact_mod_cast hc).trans hz⟩

open Filter in
/-- A fixed admissible divisor for each accuracy suffices for every prescribed
divisor tending to infinity, with the same bound on actual cross distances. -/
theorem exists_plane_colors_variable_imbalance
    (scale : ℕ → ℝ) (h : ℕ → ℕ) (hlim : Tendsto h atTop atTop)
    (hfixed : ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ n : ℕ in atTop,
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
        A.card = n ∧ B.card = n / H ∧ Disjoint A B ∧
        ((Erdos661.crossDistanceSet A B).card : ℝ) ≤ ε * scale n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
        A.card = n ∧ B.card = n / h n ∧ Disjoint A B ∧
        ((Erdos661.crossDistanceSet A B).card : ℝ) ≤ ε * scale n := by
  intro ε hε
  obtain ⟨H, hH, hgood⟩ := hfixed ε hε
  have hlarge : ∀ᶠ n : ℕ in atTop, H ≤ h n := (tendsto_atTop.mp hlim) H
  filter_upwards [hgood, hlarge] with n hn hh
  obtain ⟨A,B,ha,hb,hd,hk⟩ := hn
  exact exists_plane_colors_of_card_le ha.ge
    ((Nat.div_le_div_left hh hH).trans hb.ge) hd hk

end Fleet661
