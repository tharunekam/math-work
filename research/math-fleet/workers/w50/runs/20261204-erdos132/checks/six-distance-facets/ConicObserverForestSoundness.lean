import ConicObserverForestCore
import ConicPolynomialReductionSoundness

namespace Erdos132.ConicForest
open Erdos132.RealRootCover (Coeffs val val_agree)
open Erdos132.ConicReduction (reduction_sound bezout_sound)

theorem step_sound (t : ℝ) (bad : List Coeffs)
    (physical : ∀ j,j<bad.length → val t (bad.getD j [])≠0)
    (p f : Coeffs) (s : Step) (good : checkStep bad p f s=true)
    (prior : val t p=0) (root : val t f=0) : val t s.out=0 := by
  obtain ⟨clean,join⟩:=Bool.and_eq_true_iff.mp good
  have h : val t (reduced s.clean)=0 := by
    cases hr : s.clean with
    | none => rfl
    | some r =>
      rw [hr] at clean
      obtain ⟨raw,cert⟩:=Bool.and_eq_true_iff.mp clean
      exact reduction_sound t bad r physical cert ((val_agree t _ _ raw).symm.trans root)
  cases hj : s.join with
  | none =>
    rw [hj] at join
    rcases Bool.or_eq_true_iff.mp join with L|R
    · exact (val_agree t _ _ L).trans prior
    · exact (val_agree t _ _ R).trans h
  | some b =>
    rw [hj] at join
    obtain ⟨q,order⟩:=Bool.and_eq_true_iff.mp join
    obtain ⟨valid,out⟩:=Bool.and_eq_true_iff.mp q
    apply (val_agree t _ _ out).trans
    apply bezout_sound t b valid
    · rcases Bool.or_eq_true_iff.mp order with L|R
      · exact (val_agree t _ _ (Bool.and_eq_true_iff.mp L).1).trans prior
      · exact (val_agree t _ _ (Bool.and_eq_true_iff.mp R).1).trans h
    · rcases Bool.or_eq_true_iff.mp order with L|R
      · exact (val_agree t _ _ (Bool.and_eq_true_iff.mp L).2).trans h
      · exact (val_agree t _ _ (Bool.and_eq_true_iff.mp R).2).trans prior

theorem steps_sound (t : ℝ) (bad : List Coeffs)
    (physical : ∀ j,j<bad.length → val t (bad.getD j [])≠0)
    (ss : List Step) (p : Coeffs) (fs : List Coeffs) (checked : steps bad p fs ss=true)
    (prior : val t p=0) (roots : ∀ f∈fs,val t f=0) : val t (last p ss)=0 := by
  induction ss generalizing p fs with
  | nil => exact prior
  | cons s ss ih =>
    cases fs with
    | nil => simp [steps] at checked
    | cons f fs =>
      obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp checked
      exact ih s.out fs tail (step_sound t bad physical p f s head prior (roots f (.head _)))
        (fun r m=>roots r (.tail _ m))

end Erdos132.ConicForest
#print axioms Erdos132.ConicForest.step_sound
#print axioms Erdos132.ConicForest.steps_sound
