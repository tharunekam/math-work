import BoundedForestUniversality

/-! # Finite-height branching trees in rayless counterexamples -/

namespace OrdinalRay

open Cardinal Ordinal Set SimpleGraph
open scoped Cardinal

/-- Every negative rayless graph on an uncountable principal limit
contains a complete B-branching rooted tree of every finite height,
for any branching alphabet B of size at most aleph-one. All vertices
can avoid a prescribed countable set. -/
theorem complete_branching_tree_in_negative_principal {B V : Type}
    [LinearOrder V] [WellFoundedLT V] (branching : #B ≤ ℵ₁)
    (G : SimpleGraph V) (rayless : ¬ HasRay G) {α : Ordinal.{0}}
    (lim : Order.IsSuccLimit α) (principal : Ordinal.IsPrincipal (·+·) α)
    (uncountable : ℵ₀ < α.card) (size : typeLT V = α) (absent : α ∉ independentSpectrum G)
    (n : ℕ) (D : Set V) (forbid : D.Countable) :
    ∃ f : {w : List B // w.length ≤ n} → V, Function.Injective f ∧ (∀ w, f w ∉ D) ∧
      ∀ (w : List B) (b : B) (short : w.length < n),
        G.Adj (f ⟨w,short.le⟩) (f ⟨b::w,by simp only [List.length_cons]; omega⟩) := by
  classical
  let X := {w : List B // w.length ≤ n}
  have small : #X ≤ ℵ₁ := (Cardinal.mk_subtype_le _).trans
    ((Cardinal.mk_list_le_max B).trans (max_le Cardinal.aleph0_lt_aleph_one.le branching))
  let parent (w : X) : Option X := if w.val = [] then none else
    some ⟨w.val.tail, (by simp only [List.length_tail]; omega : w.val.tail.length ≤ w.val.length).trans w.property⟩
  let remaining (w : X) := n - w.val.length
  have bounded (w : X) : remaining w ≤ n := Nat.sub_le _ _
  have height (x p : X) (h : parent x = some p) : remaining p = remaining x+1 := by
    obtain ⟨w,hw⟩ := x
    cases w with
    | nil => simp [parent] at h
    | cons b w =>
      have hwshort : w.length + 1 ≤ n := hw
      have peq : p.val = w := by
        have eq : (⟨w,by omega⟩ : X) = p := by simpa [parent] using h
        exact (congrArg Subtype.val eq).symm
      dsimp only [remaining]
      rw [peq,List.length_cons]
      omega
  obtain ⟨f,inj,avoid,edges⟩ := negative_principal_contains_bounded_forest small G rayless lim principal
    uncountable size absent parent remaining n bounded height D forbid
  refine ⟨f,inj,avoid,?_⟩
  intro w b short
  apply edges
  simp [parent]

end OrdinalRay

#print axioms OrdinalRay.complete_branching_tree_in_negative_principal
