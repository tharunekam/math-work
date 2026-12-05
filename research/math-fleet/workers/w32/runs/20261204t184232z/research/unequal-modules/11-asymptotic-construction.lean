
namespace Fleet661

open Filter Asymptotics

/-- A fixed modulus depending on the desired accuracy gives exact planar masks
of cardinalities n and floor(n/H) for every sufficiently large n. -/
theorem unequal_planar_masks_fixed_imbalance :
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ n : ℕ in atTop,
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n ∧ B.card = n/H ∧
        Disjoint A B ∧ ((Erdos661.crossDistanceSet A B).card : ℝ) ≤
          ε*((n:ℝ)/(Real.log (n:ℝ)).sqrt) := by
  classical
  obtain ⟨C,hC,bound⟩ := representedNatUpTo_card_isBigO.exists_nonneg
  obtain ⟨N,hN⟩ := eventually_atTop.mp bound.bound
  intro ε hε
  obtain ⟨mp,_,_,hRep,hRatio⟩ := exists_split_squarefree_normZeroResidues_ratio_gt
    (16*(C+1)/ε)
  let M : ℕ := mp
  have hM : 0 < M := mp.property
  letI : NeZero M := ⟨hM.ne'⟩
  let H : ℕ := (normZeroResidues (ZMod M)).card-1
  have hRatio' : 16*(C+1)/ε < (H:ℝ)/(M:ℝ) := hRatio
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have hbudget := unequal_palette_real_ratio_budget hε hMR hRatio'
  have hHR : (0:ℝ) < H := by
    by_contra! hneg
    have hz := div_nonpos_of_nonpos_of_nonneg hneg hMR.le
    have hpos : 0 < 16*(C+1)/ε := by positivity
    linarith
  have hH : 0 < H := by exact_mod_cast hHR
  refine ⟨H,hH,?_⟩
  filter_upwards [eventually_ge_atTop (H^2),eventually_ge_atTop (H*N),
    eventually_ge_atTop (H*2),eventually_ge_atTop (2:ℕ)] with n hHn hHN hH2 hn
  let T := (n/H).sqrt+1
  let X := 2*M*T^2
  have hlarge := interpolation_color_card_lower H n T hH rfl
  have hsmall : n/H ≤ T^2 := (Nat.lt_succ_sqrt' (n/H)).le
  have hcap := interpolation_color_card_upper H n T hH hHn rfl
  have hNX := interpolation_count_threshold H M n T X N hH hM hHN rfl rfl
  have h2X := interpolation_count_threshold H M n T X 2 hH hM hH2 rfl rfl
  have hXX := interpolation_n_le_X_sq H M n T X hH hM hHn rfl rfl
  have hlogs := sqrt_log_le_two_mul_sqrt_log_of_le_sq n X hn hXX
  have hsn : 0 < Real.sqrt (Real.log (n:ℝ)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  have hsX : 0 < Real.sqrt (Real.log (X:ℝ)) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))
  have hSXN : H*X ≤ 8*M*n := by
    calc
      H*X = 2*M*(H*T^2) := by dsimp [X]; ring
      _ ≤ 2*M*(4*n) := Nat.mul_le_mul_left _ hcap
      _ = _ := by ring
  have hSXR : (H:ℝ)*(X:ℝ) ≤ 8*(M:ℝ)*(n:ℝ) := by exact_mod_cast hSXN
  have hanalytic : ((representedNatUpTo X).card : ℝ) ≤ C*((X:ℝ)/(Real.log (X:ℝ)).sqrt) := by
    have hx := hN X hNX
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg X) hsX.le)] using hx
  obtain ⟨A,B,ha,hb,hd,hpal⟩ := exists_unequal_normZero_plane_colors M T hRep
  apply exists_plane_colors_of_card_le (A:=A) (B:=B) (n:=n) (m:=n/H)
  · exact ha.symm ▸ hlarge
  · exact hb.symm ▸ hsmall
  · exact hd
  · have hpalR : ((Erdos661.crossDistanceSet A B).card : ℝ) ≤
        ((representedNatUpTo X).card : ℝ) := by exact_mod_cast hpal
    exact hpalR.trans (hanalytic.trans (unequal_palette_interpolation_real hC hε hHR hMR.le
      (Nat.cast_nonneg n) (Nat.cast_nonneg X) hsn hsX hlogs hSXR hbudget))

/-- Given any prescribed divergence h(n) to infinity, there are, for every
large n at every fixed positive accuracy, disjoint n- and floor(n/h(n))-point
planar sets beating the classical scale of the larger color. -/
theorem unequal_planar_masks_any_divergent_imbalance (h : ℕ → ℕ)
    (hh : Tendsto h atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n ∧ B.card = n/(h n) ∧
        Disjoint A B ∧ ((Erdos661.crossDistanceSet A B).card : ℝ) ≤
          ε*((n:ℝ)/(Real.log (n:ℝ)).sqrt) :=
  exists_plane_colors_variable_imbalance (fun n : ℕ => (n:ℝ)/(Real.log (n:ℝ)).sqrt)
    h hh unequal_planar_masks_fixed_imbalance

end Fleet661
