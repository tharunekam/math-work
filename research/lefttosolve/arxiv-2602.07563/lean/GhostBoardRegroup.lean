import GhostPhysicalLaw
import GhostDisintegration

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostBoardRegroup

open WastlundExponentialBoard WastlundGhostDisintegration

abbrev Raw (m n : ℕ) := (Fin m → Fin n → ℝ) × (Fin n → ℝ)
abbrev Columns (m n : ℕ) := WastlundAdaptiveRace.Board (Fin m) (Fin n)
abbrev Flat (m n : ℕ) := (Option (Fin m) × Fin n) → ℝ
abbrev rawLaw (m n : ℕ) (h : ℝ) := (boardLaw m n).prod (law (Fin n) h)
abbrev columnLaw (m n : ℕ) (h : ℝ) :=
  WastlundAdaptiveRace.boardLaw (Fin n) h (fun _ : Fin m => (1:ℝ))

def rawFlat {m n : ℕ} (p : Raw m n) (e : Option (Fin m) × Fin n) : ℝ :=
  e.1.elim (p.2 e.2) (fun r => p.1 r e.2)

def regroup (m n : ℕ) : Raw m n ≃ᵐ Columns m n where
  toFun p c := (p.2 c, fun r => p.1 r c)
  invFun v := (fun r c => (v c).2 r, fun c => (v c).1)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun p : Raw m n => fun c : Fin n => (p.2 c,fun r : Fin m => p.1 r c))
    fun_prop
  measurable_invFun := by
    change Measurable (fun v : Columns m n => ((fun r : Fin m => fun c : Fin n => (v c).2 r),
      fun c : Fin n => (v c).1))
    fun_prop

def columnFlat (m n : ℕ) : Columns m n ≃ᵐ Flat m n where
  toFun := WastlundGhostPhysicalLaw.flatten
  invFun f c := (f (none,c), fun r => f (some r,c))
  left_inv _ := rfl
  right_inv f := by funext e; rcases e with ⟨o,c⟩; cases o <;> rfl
  measurable_toFun := WastlundGhostPhysicalLaw.measurableFlatten
  measurable_invFun := by
    change Measurable (fun f : Flat m n => fun c : Fin n =>
      (f (none,c),fun r : Fin m => f (some r,c)))
    fun_prop

theorem rawFlatLaw (m n : ℕ) {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (@rawFlat m n) (rawLaw m n h)
      (Measure.pi fun e : Option (Fin m) × Fin n => expMeasure (e.1.elim h (fun _ => 1))) := by
  classical
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure h) := isProbabilityMeasure_expMeasure hh
  letI (e : Option (Fin m) × Fin n) : IsProbabilityMeasure (expMeasure (e.1.elim h (fun _ => 1))) :=
    isProbabilityMeasure_expMeasure (by cases e.1 <;> simp [hh])
  have hm : Measurable (@rawFlat m n) := by
    apply measurable_pi_iff.mpr
    rintro ⟨o,c⟩
    cases o with
    | none => exact (measurable_pi_apply c).comp measurable_snd
    | some r => exact (measurable_pi_apply c).comp ((measurable_pi_apply r).comp measurable_fst)
  refine ⟨hm,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let O := univ.pi (fun r : Fin m => univ.pi (fun c : Fin n => s (some r,c)))
  let G := univ.pi (fun c : Fin n => s (none,c))
  have he : rawFlat ⁻¹' (univ.pi s) = O ×ˢ G := by
    ext p
    change (∀ e ∈ (univ : Set (Option (Fin m) × Fin n)), rawFlat p e ∈ s e) ↔
      (∀ r ∈ univ, ∀ c ∈ univ, p.1 r c ∈ s (some r,c)) ∧ ∀ c ∈ univ, p.2 c ∈ s (none,c)
    simp only [Set.mem_univ,forall_true_left]
    constructor
    · intro hv
      exact ⟨fun r c => hv (some r,c), fun c => hv (none,c)⟩
    · rintro ⟨hO,hG⟩ ⟨o,c⟩
      cases o with
      | none => exact hG c
      | some r => exact hO r c
  rw [he, Measure.prod_prod]
  simp only [O,G,boardLaw,rowLaw,law,Measure.pi_pi,Fintype.prod_prod_type,
    Fintype.prod_option,Option.elim_none,Option.elim_some]
  ac_rfl

theorem regroupLaw (m n : ℕ) {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (regroup m n) (rawLaw m n h) (columnLaw m n h) := by
  have hc : MeasurePreserving (columnFlat m n) (columnLaw m n h)
      (Measure.pi fun e : Option (Fin m) × Fin n => expMeasure (e.1.elim h (fun _ => 1))) :=
    WastlundGhostPhysicalLaw.flattenLaw h hh
  exact (MeasurePreserving.symm (columnFlat m n) hc).comp (rawFlatLaw m n hh)

theorem integralRegroup (m n : ℕ) {h : ℝ} (hh : 0 < h) (Y : Columns m n → ℂ) :
    (∫ p, Y (regroup m n p) ∂rawLaw m n h) = ∫ v, Y v ∂columnLaw m n h :=
  (regroupLaw m n hh).integral_comp' Y

end WastlundGhostBoardRegroup
