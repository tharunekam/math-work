import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

namespace W9061591.WilsonPermutation
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter
open scoped Topology BigOperators

theorem moment_permute {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ) {n : ℕ}
    (π : Equiv.Perm (Fin n)) (v : Fin n → C.Token)
    (x : Fin n → Site (C.period p*C.denominator N)) :
    C.finiteMoment N p (v ∘ π) (x ∘ π) = C.finiteMoment N p v x := by
  apply integral_congr_ae
  exact Eventually.of_forall fun U => Equiv.prod_comp π (fun i => C.insertion N p (v i) (x i) U)

private def permuteGrid {A : Type*} {n : ℕ} (π : Equiv.Perm (Fin n)) : (Fin n → A) ≃ (Fin n → A) where
  toFun x := x ∘ π
  invFun x := x ∘ π.symm
  left_inv x := by funext i; simp [Function.comp_def]
  right_inv x := by funext i; simp [Function.comp_def]

theorem smear_permute {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ) {n : ℕ}
    (π : Equiv.Perm (Fin n)) (v : Fin n → C.Token) (a b : WilsonFamily.SeparatedTest n)
    (pullback : ∀ x : Points n, b x = a (WithLp.toLp 2 (x.ofLp ∘ π))) :
    C.smear N p (v ∘ π) a = C.smear N p v b := by
  let A := Site (C.period p*C.denominator N)
  let f := fun x : Fin n → A =>
    a (WithLp.toLp 2 fun i => C.place N p (x i)) * C.finiteMoment N p (v ∘ π) x
  unfold WilsonFamily.smear
  congr 1
  change ∑ x, f x = _
  rw [← (permuteGrid (A := A) π).sum_comp f]
  apply Finset.sum_congr rfl
  intro x _
  change a (WithLp.toLp 2 fun i => C.place N p (x (π i))) * C.finiteMoment N p (v ∘ π) (x ∘ π) = _
  rw [moment_permute, pullback]
  rfl

theorem any_limit_pairing_permute {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    {K : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ} (conv : C.Converges order K)
    {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n → C.Token) (a b : WilsonFamily.SeparatedTest n)
    (pullback : ∀ x : Points n, b x = a (WithLp.toLp 2 (x.ofLp ∘ π))) :
    (∫ x, a x*K (v ∘ π) x) = ∫ x, b x*K v x := by
  obtain ⟨wa,ra,ina,outa⟩ := conv n (v ∘ π) a
  obtain ⟨wb,rb,inb,outb⟩ := conv n v b
  have e : (fun k => ra (order k)) =ᶠ[atTop] fun k => rb (order k) := by
    filter_upwards [wa,wb] with k ha hb
    exact tendsto_nhds_unique (ina _ ha) (by simpa only [smear_permute C _ _ π v a b pullback] using inb _ hb)
  exact tendsto_nhds_unique (outa.congr' e) outb

end W9061591.WilsonPermutation
