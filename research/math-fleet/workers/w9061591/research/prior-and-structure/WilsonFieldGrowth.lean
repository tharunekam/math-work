import WilsonTruncatedGram
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset

namespace W9061591.MaxwellSectors
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open YangMills
open scoped BigOperators

private noncomputable def eraseSlack {k : ℕ} (z : Sym (Option (Fin 6)) k) : Fin 6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => z.val.toFinsupp (some i))

private theorem balance {k : ℕ} (z : Sym (Option (Fin 6)) k) :
    z.val.toFinsupp none + Finsupp.degree (eraseSlack z) = k := by
  have degree : Finsupp.degree (z.val.toFinsupp) = k := by
    calc
      _ = (z.val.toFinsupp.toMultiset).card := (Finsupp.card_toMultiset _).symm
      _ = _ := by simpa only [Multiset.toFinsupp_toMultiset] using z.property
  simpa only [Finsupp.degree_eq_sum,Fintype.sum_option] using degree

private theorem eraseSlack_inj (k : ℕ) :
    Function.Injective (eraseSlack (k := k)) := by
  intro a b h
  apply Subtype.ext
  apply Multiset.toFinsupp.injective
  ext i
  cases i with
  | none =>
    have ha := balance a
    have hb := balance b
    rw [h] at ha
    omega
  | some i => exact congrArg (fun x : Fin 6 →₀ ℕ => x i) h

theorem six_variable_rank_lower (k : ℕ) :
    (k+6).choose k ≤ Module.finrank ℂ (MvPolynomial.restrictTotalDegree (Fin 6) ℂ k) := by
  classical
  let D := {s : Fin 6 →₀ ℕ | s.sum (fun _ e => e) ≤ k}
  let idx : Sym (Option (Fin 6)) k → D := fun z => ⟨eraseSlack z,by
    change Finsupp.degree (eraseSlack z) ≤ k
    have h := balance z
    omega⟩
  have hi : Function.Injective idx := fun x y h => eraseSlack_inj k (congrArg Subtype.val h)
  let b := MvPolynomial.basisRestrictSupport ℂ D
  have li := b.linearIndependent.comp idx hi
  let basis := Module.finBasis ℂ (MvPolynomial.restrictTotalDegree (Fin 6) ℂ k)
  have h := basis.card_le_card_of_linearIndependent li
  simp only [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin] at h
  simpa only [show 6+1+k-1=k+6 by omega] using h

theorem hierarchy_rank_growth {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (hg : g.IsSimple) (hc : HasCurvatureFieldContent T) (k : ℕ) :
    (k+6).choose k ≤ Module.finrank ℂ (T.Field (k*4)) := by
  obtain ⟨L,hL⟩ := hierarchy_contains_six_variable_polynomials T hg hc k
  let b := Module.finBasis ℂ (MvPolynomial.restrictTotalDegree (Fin 6) ℂ k)
  let t := Module.finBasis ℂ (T.Field (k*4))
  have bound := t.card_le_card_of_linearIndependent (b.linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hL))
  exact (six_variable_rank_lower k).trans (by simpa only [Fintype.card_fin] using bound)

theorem reconstructed_labels_infinite {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (hg : g.IsSimple) (hc : HasCurvatureFieldContent T) (hr : T.Reconstructed) :
    ¬ FiniteDimensional ℂ T.labels.carrier := by
  intro hf
  let k := Module.finrank ℂ T.labels.carrier
  let a := Module.finBasis ℂ (T.Field (k*4))
  let b := Module.finBasis ℂ T.labels.carrier
  have small := b.card_le_card_of_linearIndependent
    (a.linearIndependent.map' (T.toLabel (k*4)) (LinearMap.ker_eq_bot.mpr (hr.injective _)))
  have upper : Module.finrank ℂ (T.Field (k*4)) ≤ k := by simpa only [Fintype.card_fin] using small
  have large : k+1 ≤ (k+6).choose k := by
    simpa only [Nat.choose_succ_self_right] using Nat.choose_le_choose k (show k+1 ≤ k+6 by omega)
  exact Nat.not_succ_le_self k (large.trans ((hierarchy_rank_growth T hg hc k).trans upper))

end W9061591.MaxwellSectors
