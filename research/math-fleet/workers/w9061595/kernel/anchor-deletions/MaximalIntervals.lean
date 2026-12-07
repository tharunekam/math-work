import OrbitInduction
import AnchorPalette

/-! Extend an arbitrary eleven-point packing to a maximal one. Interval witnesses
and deletions of their anchors certify its entire downward-closed family. -/

namespace EFL11.Cyclic.Maximal
abbrev Family := Finset Block

def saturated (R : Family) : Prop := ∀ e, e ∉ R → ¬ packing (insert e R)

theorem exists_saturated (P : Family) (ok : packing P) :
    ∃ R : Family, P ⊆ R ∧ packing R ∧ saturated R := by
  classical
  by_cases maximal : saturated P
  · exact ⟨P,fun _ h => h,ok,maximal⟩
  · change ¬ ∀ e, e ∉ P → ¬ packing (insert e P) at maximal
    push_neg at maximal
    obtain ⟨e,absent,next⟩ := maximal
    obtain ⟨R,sub,good,done⟩ := exists_saturated (insert e P) next
    exact ⟨R,(Finset.subset_insert e P).trans sub,good,done⟩
termination_by Fintype.card Block - P.card
decreasing_by
  have bound := Finset.card_le_univ (insert e P)
  rw [Finset.card_insert_of_notMem absent] at bound ⊢
  omega

def below (Q : Family → Prop) (R : Family) : Prop :=
  ∀ P ⊆ R, packing P → Q P → hasPalette P

theorem interval_and_deletions (Q : Family → Prop) (A R : Family)
    (interval : ∀ P, A ⊆ P → P ⊆ R → packing P → Q P → hasPalette P)
    (deletions : ∀ a ∈ A, below Q (R.erase a)) : below Q R := by
  classical
  intro P sub pack keep
  by_cases anchors : A ⊆ P
  · exact interval P anchors sub pack keep
  · obtain ⟨a,inside,missing⟩ := Finset.not_subset.mp anchors
    apply deletions a inside P _ pack keep
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun eq => missing (eq ▸ hx),sub hx⟩

theorem from_maximal (Q : Family → Prop)
    (increasing : ∀ P R : Family, P ⊆ R → Q P → Q R)
    (verify : ∀ R, packing R → saturated R → Q R → below Q R)
    (P : Family) (pack : packing P) (keep : Q P) : hasPalette P := by
  obtain ⟨R,sub,good,done⟩ := exists_saturated P pack
  exact verify R good done (increasing P R sub keep) P sub pack keep

theorem transport_below (Q : Family → Prop) (R : Family) (p : Point ≃ Point)
    (invariant : ∀ P, Q P → Q (relabel p P)) (certificate : below Q (relabel p R)) :
    below Q R := by
  intro P sub ok prop
  apply palette_pullback p P
  apply certificate (relabel p P) _ (packing_relabel p ok) (invariant P prop)
  exact Finset.image_subset_image sub

#print axioms exists_saturated
#print axioms interval_and_deletions
#print axioms from_maximal
#print axioms transport_below
end EFL11.Cyclic.Maximal
