import Mathlib

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- Every level of a surjective additive map has exactly the same finite size. -/
theorem additive_probe_fiber_card {A K : Type*} [AddCommGroup A] [Fintype A]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    (L : A →+ K) (onto : Function.Surjective L) (b c : K) :
    (univ.filter (fun a : A => L a=b)).card=(univ.filter (fun a : A => L a=c)).card := by
  classical
  have forward (u v : K) :
      (univ.filter (fun a : A => L a=u)).card ≤ (univ.filter (fun a : A => L a=v)).card := by
    obtain ⟨z,hz⟩ := onto (v-u)
    apply card_le_card_of_injOn (fun a : A => a+z)
    · intro a ha
      have val := (mem_filter.mp ha).2
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_add,val,hz]; abel⟩
    · intro a _ a' _ eq
      exact add_right_cancel eq
  exact le_antisymm (forward b c) (forward c b)

/-- The count includes arbitrary target sets, including empty sets. -/
theorem additive_probe_target_count {A K : Type*} [AddCommGroup A] [Fintype A]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    (L : A →+ K) (onto : Function.Surjective L) (T : Finset K) :
    Fintype.card K*(univ.filter (fun a : A => L a ∈ T)).card=T.card*Fintype.card A := by
  classical
  let f := (univ.filter (fun a : A => L a=0)).card
  have sumF (S : Finset K) : (univ.filter (fun a : A => L a ∈ S)).card=S.card*f := by
    rw [← sum_card_fiberwise_eq_card_filter (univ : Finset A) S L]
    calc
      _ = ∑ _b ∈ S, f := sum_congr rfl (fun b _ => additive_probe_fiber_card L onto b 0)
      _ = S.card*f := by simp
  have full : Fintype.card A=Fintype.card K*f := by simpa using sumF univ
  rw [sumF T,full]
  ac_rfl

/-- Scalar evaluation as an additive map of the coefficients of a linear form. -/
noncomputable def markProbeEval {I K : Type*} [Fintype I] [Field K] (v : I → K) :
    (I → K) →+ K where
  toFun a := ∑ i, a i*v i
  map_zero' := by simp
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]

theorem mark_probe_eval_surjective {I K : Type*} [Fintype I] [Field K]
    {v : I → K} (nz : v ≠ 0) : Function.Surjective (markProbeEval v) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    apply nz
    ext i
    exact h i
  intro b
  refine ⟨fun j => if j=i then b/v i else 0,?_⟩
  change (∑ j, (if j=i then b/v i else 0)*v j)=b
  simp [ite_mul,hi]

/-- Across every nonzero vertical defect, bad linear forms have total
density at most |D| |T| / |K|, independently of the output dimension. -/
theorem bad_original_scalar_probes {I K : Type*} [Fintype I] [Field K] [Fintype K]
    [DecidableEq K] (D : Finset (I → K)) (T : Finset K) (nz : ∀ v ∈ D, v ≠ 0) :
    Fintype.card K*(univ.filter (fun a : I → K => ∃ v ∈ D, markProbeEval v a ∈ T)).card
      ≤ D.card*T.card*Fintype.card (I → K) := by
  classical
  let bad (v : I → K) := univ.filter (fun a : I → K => markProbeEval v a ∈ T)
  have eq : univ.filter (fun a : I → K => ∃ v ∈ D, markProbeEval v a ∈ T) = D.biUnion bad := by
    ext a
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,bad]
  rw [eq]
  calc
    _ ≤ Fintype.card K*(∑ v ∈ D, (bad v).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ v ∈ D, Fintype.card K*(bad v).card := by rw [Finset.mul_sum]
    _ = ∑ _v ∈ D, T.card*Fintype.card (I → K) := sum_congr rfl (fun v hv =>
      additive_probe_target_count (markProbeEval v) (mark_probe_eval_surjective (nz v hv)) T)
    _ = _ := by simp [Nat.mul_assoc]

end E138Regularity.PhysicalProbeSampling
