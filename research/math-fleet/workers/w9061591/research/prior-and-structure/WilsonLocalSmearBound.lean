import WilsonLocalGridCount
namespace W9061591.WilsonBoxCount
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonUV WilsonConstruction
open scoped BigOperators

theorem local_smear_mesh_bound {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (N p r : ℕ)
    (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n) {K M : ℝ}
    (hk : 0 ≤ K) (hM : 0 ≤ M) (bound : ∀ y, ‖t y‖ ≤ K)
    (support : ∀ y, t y ≠ 0 → ‖y‖ ≤ (r:ℝ))
    (moment : ∀ x, ‖C.finiteMoment N p v x‖ ≤ M) :
    ‖C.smear N p v t‖ ≤ (2*(r:ℝ)+C.mesh N)^(4*n)*(K*M) := by
  classical
  let d := (C.denominator N).val
  let L := C.period p*C.denominator N
  let k := r*d
  let S : Finset (Fin n → Site L) := Finset.univ.filter (InBox k)
  let f := fun x : Fin n → Site L => t (WithLp.toLp 2 (fun i => C.place N p (x i))) * C.finiteMoment N p v x
  have hc : S.card ≤ (2*k+1)^(4*n) := by
    let e : ↥S ≃ {x : Fin n → Site L // InBox k x} :=
      Equiv.subtypeEquivRight (fun x => by simp [S])
    calc
      S.card = Nat.card ↥S := by simp [Nat.card_eq_fintype_card]
      _ = _ := Nat.card_congr e
      _ ≤ _ := local_card_bound L n k
  have trunc : ∑ x, f x = S.sum f := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    dsimp only [f]
    apply mul_eq_zero.mpr
    left
    by_contra he
    exact hx (by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]; exact grid_in_box C N p n r x (support _ he))
  have hsum : ‖∑ x, f x‖ ≤ ((2*k+1:ℕ):ℝ)^(4*n)*(K*M) := by
    rw [trunc]
    calc
      _ ≤ S.sum (fun x => ‖f x‖) := norm_sum_le _ _
      _ ≤ S.sum (fun _ => K*M) := Finset.sum_le_sum fun x _ => by
        dsimp only [f]
        rw [norm_mul]
        exact mul_le_mul (bound _) (moment _) (norm_nonneg _) hk
      _ = (S.card:ℝ)*(K*M) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg hk hM)
  let δ := C.mesh N
  have hd : 0 < (d:ℝ) := by dsimp [d]; exact_mod_cast (C.denominator N).property
  have mesh : δ = (d:ℝ)⁻¹ := rfl
  have pos : 0 ≤ δ := by rw [mesh]; positivity
  have scale : δ*((2*k+1:ℕ):ℝ) = 2*(r:ℝ)+δ := by
    simp only [k,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,mesh]
    field_simp [hd.ne']
    <;> ring
  change ‖(δ:ℂ)^(4*n)*∑ x, f x‖ ≤ _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
  calc
    _ ≤ δ^(4*n)*(((2*k+1:ℕ):ℝ)^(4*n)*(K*M)) := mul_le_mul_of_nonneg_left hsum (pow_nonneg pos _)
    _ = (2*(r:ℝ)+δ)^(4*n)*(K*M) := by rw [← mul_assoc,← mul_pow,scale]

theorem local_smear_bound {g : GaugeGroup} (C : WilsonFamily g) {n : ℕ} (N p r : ℕ)
    (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n) {K M : ℝ}
    (hk : 0 ≤ K) (hM : 0 ≤ M) (bound : ∀ y, ‖t y‖ ≤ K)
    (support : ∀ y, t y ≠ 0 → ‖y‖ ≤ (r:ℝ))
    (moment : ∀ x, ‖C.finiteMoment N p v x‖ ≤ M) :
    ‖C.smear N p v t‖ ≤ (2*(r:ℝ)+1)^(4*n)*(K*M) := by
  have hnat : 1 ≤ (C.denominator N).val := (C.denominator N).property
  have hden : (1:ℝ) ≤ (C.denominator N).val := by exact_mod_cast hnat
  have one : C.mesh N ≤ 1 := inv_le_one_of_one_le₀ hden
  have pos : 0 ≤ C.mesh N := by unfold WilsonFamily.mesh; positivity
  exact (local_smear_mesh_bound C N p r v t hk hM bound support moment).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (mul_nonneg hk hM))

end W9061591.WilsonBoxCount
