import WilsonJetInnerInvariant
import WilsonPolynomialSectors

namespace W9061591.MaxwellSectors
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Maxwell
open scoped BigOperators InnerProductSpace

private noncomputable abbrev bounded {g : GaugeGroup} (B : Coordinates g) (d : ℕ) :=
  MvPolynomial.restrictSupport ℂ {s : B.Key →₀ ℕ | Finsupp.weight (fun i : B.Key => i.1+2) s ≤ d}

noncomputable def linearProbe {g : GaugeGroup} (B : Coordinates g) {j : ℕ}
    (f : B.shell j →ₗ[ℝ] ℝ) : B.Pol :=
  ∑ i, MvPolynomial.C ((f (B.basis j i) : ℝ) : ℂ) * MvPolynomial.X ⟨j,i⟩

theorem eval_linearProbe {g : GaugeGroup} (B : Coordinates g) {j : ℕ}
    (f : B.shell j →ₗ[ℝ] ℝ) (A : B.Tower) :
    B.eval A (linearProbe B f) = ((f (A j) : ℝ) : ℂ) := by
  have h : ∑ i, (B.basis j).repr (A j) i * f (B.basis j i) = f (A j) := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg f ((B.basis j).sum_repr (A j))
  calc
    B.eval A (linearProbe B f) =
        ∑ i, ((f (B.basis j i) : ℝ) : ℂ) * ((B.basis j).repr (A j) i : ℝ) := by
      simp [linearProbe,Coordinates.eval]
    _ = _ := by simpa only [Complex.ofReal_sum,Complex.ofReal_mul,mul_comm] using congrArg Complex.ofReal h

theorem bounded_linearProbe {g : GaugeGroup} (B : Coordinates g) {j : ℕ}
    (f : B.shell j →ₗ[ℝ] ℝ) : linearProbe B f ∈ bounded B (j+2) := by
  classical
  apply Submodule.sum_mem
  intro i _
  rw [MvPolynomial.C_mul_X_eq_monomial]
  apply (MvPolynomial.monomial_mem_restrictSupport ℂ).mpr
  left
  change Finsupp.weight (fun k : B.Key => k.1+2) (Finsupp.single ⟨j,i⟩ 1) ≤ j+2
  simp [Finsupp.weight_single]

private theorem bounded_mul {g : GaugeGroup} (B : Coordinates g) {a b : ℕ} {p q : B.Pol}
    (hp : p ∈ bounded B a) (hq : q ∈ bounded B b) : p*q ∈ bounded B (a+b) := by
  classical
  apply (MvPolynomial.mem_restrictSupport_iff ℂ).mpr
  intro s hs
  obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hs)
  have wi := (MvPolynomial.mem_restrictSupport_iff ℂ).mp hp hi
  have wj := (MvPolynomial.mem_restrictSupport_iff ℂ).mp hq hj
  change Finsupp.weight (fun k : B.Key => k.1+2) (i+j) ≤ a+b
  rw [map_add]
  exact add_le_add wi wj

noncomputable def readColor {g : GaugeGroup} (B : Coordinates g) {j : ℕ}
    (a b : Axis) (v : Fin j → Spacetime) (i : Fin B.m) : B.shell j →ₗ[ℝ] ℝ where
  toFun A := A.val a b v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def gram {g : GaugeGroup} (B : Coordinates g) {j k : ℕ}
    (a b c d : Axis) (v : Fin j → Spacetime) (w : Fin k → Spacetime) : B.Pol :=
  ∑ i, linearProbe B (readColor B a b v i) * linearProbe B (readColor B c d w i)

theorem eval_gram {g : GaugeGroup} (B : Coordinates g) {j k : ℕ}
    (a b c d : Axis) (v : Fin j → Spacetime) (w : Fin k → Spacetime) (A : B.Tower) :
    B.eval A (gram B a b c d v w) =
      ((inner ℝ ((A j).val a b v) ((A k).val c d w) : ℝ) : ℂ) := by
  have ri (x y : Color B.m) : ((inner ℝ x y : ℝ) : ℂ) =
      ∑ i, (x i : ℂ)*(y i : ℂ) := by
    rw [PiLp.inner_apply,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Real.inner_apply,Complex.ofReal_mul,mul_comm]
  unfold gram
  rw [map_sum,ri]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,eval_linearProbe,eval_linearProbe]
  rfl

theorem gram_mem_sector {g : GaugeGroup} (B : Coordinates g) {j k : ℕ}
    (a b c d : Axis) (v : Fin j → Spacetime) (w : Fin k → Spacetime) :
    gram B a b c d v w ∈ sector B ((j+2)+(k+2)) := by
  constructor
  · apply Submodule.sum_mem
    intro i _
    exact bounded_mul B (bounded_linearProbe B _) (bounded_linearProbe B _)
  · intro u A
    rw [eval_gram,eval_gram]
    exact congrArg Complex.ofReal (jet_pair_invariant B u _ _ a b c d v w)

end W9061591.MaxwellSectors
