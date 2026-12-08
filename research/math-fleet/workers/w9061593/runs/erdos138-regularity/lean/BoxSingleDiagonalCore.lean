import BoxCoordinatePermutationCore

namespace E138Regularity.Higher
open Finset
open scoped BigOperators ComplexConjugate
open Classical

def reflectAt {X : Type*} {m : ℕ} (F : (Fin m → Bool) → (Fin m → X) → ℂ)
    (i : Fin m) (b : Bool) : (Fin m → Bool) → (Fin m → X) → ℂ :=
  fun v => F (Function.update v i b)

private theorem cons_head_update {m : ℕ} (v : Fin (m+1) → Bool) (b : Bool) :
    Fin.cons b (Fin.tail v)=Function.update v 0 b := by
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp

private theorem conjugate_reflection {X : Type*} {m : ℕ}
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) (i : Fin (m+1)) (b : Bool) :
    reflectHead (permuteBoxFamily (Equiv.swap 0 i) F) b =
      permuteBoxFamily (Equiv.swap 0 i) (reflectAt F i b) := by
  classical
  let e := Equiv.swap 0 i
  funext v x
  change F ((Fin.cons b (Fin.tail v)) ∘ e) (x ∘ e)=F (Function.update (v ∘ e) i b) (x ∘ e)
  rw [cons_head_update]
  apply congrArg (fun z => F z (x ∘ e))
  funext j
  have ei : e i=0 := by simp [e]
  by_cases eq : j=i
  · subst j
    simp [Function.comp_apply,ei]
  · have neq : e j≠0 := fun z => eq (e.injective (z.trans ei.symm))
    simp [Function.comp_apply,eq,neq]

theorem box_any_reflections {X : Type*} [Fintype X] {m : ℕ}
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) (i : Fin (m+1)) :
    ‖endpointBoxAverage F‖ ≤
      ((endpointBoxAverage (reflectAt F i false)).re+(endpointBoxAverage (reflectAt F i true)).re)/2 := by
  have e := box_two_reflections (permuteBoxFamily (Equiv.swap 0 i) F)
  simpa only [conjugate_reflection,average_permuted_family] using e

private theorem exists_reflect_ge {X : Type*} [Fintype X] {m : ℕ}
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) (i : Fin (m+1)) :
    ∃ b : Bool, ‖endpointBoxAverage F‖ ≤ ‖endpointBoxAverage (reflectAt F i b)‖ := by
  have both := box_any_reflections F i
  by_cases h : ‖endpointBoxAverage F‖ ≤ (endpointBoxAverage (reflectAt F i false)).re
  · exact ⟨false,h.trans (Complex.re_le_norm _)⟩
  · refine ⟨true,le_trans ?_ (Complex.re_le_norm _)⟩
    linarith only [both,lt_of_not_ge h]

def overwriteBoxLabels {m : ℕ} (S : Finset (Fin m)) (a v : Fin m → Bool) :
    Fin m → Bool := fun i => if i∈S then a i else v i

private theorem freeze_box_labels {X : Type*} [Fintype X] {m : ℕ}
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) (S : Finset (Fin (m+1))) :
    ∃ a : Fin (m+1) → Bool, ‖endpointBoxAverage F‖ ≤
      ‖endpointBoxAverage (fun v => F (overwriteBoxLabels S a v))‖ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => false,?_⟩
    simp [overwriteBoxLabels]
  | @insert i S fresh ih =>
    obtain ⟨a,old⟩ := ih
    let H := fun v => F (overwriteBoxLabels S a v)
    obtain ⟨b,gain⟩ := exists_reflect_ge H i
    refine ⟨Function.update a i b,old.trans ?_⟩
    have same : reflectAt H i b=fun v => F (overwriteBoxLabels (insert i S) (Function.update a i b) v) := by
      funext v x
      apply congrArg (fun z => F z x)
      funext j
      by_cases ji : j=i
      · subst j
        simp [overwriteBoxLabels,fresh]
      · simp [overwriteBoxLabels,ji]
    rw [← same]
    exact gain

/-- A mixed endpoint-box average is bounded by a completely diagonal
box formed from just one of its original vertex functions. There is
no numerical loss and no dependence of the selected vertex on the
endpoints in the average. -/
theorem box_single_diagonal {X : Type*} [Fintype X] {m : ℕ}
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) :
    ∃ a : Fin (m+1) → Bool,
      ‖endpointBoxAverage F‖ ≤ ‖endpointBoxAverage (fun _ : Fin (m+1) → Bool => F a)‖ := by
  obtain ⟨a,le⟩ := freeze_box_labels F univ
  exact ⟨a,by simpa [overwriteBoxLabels] using le⟩

end E138Regularity.Higher
