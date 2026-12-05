import DualShape
import RegisteredAlexanderDual

/-! The exact extension problem on each original board is equivalent to
finding an integral-acyclic spanning candidate in its Alexander dual. The
geometry of the correspondence was developed in the finite-shape support. -/
namespace W112.RegisteredDualTreeCriterion

open OMA.S_mo_364725
open W112.DualShape
open W112.ComplementGrades (Matches)

variable {m n d : ℕ} {X : Family m}

theorem candidate_matches (dim : m=n+d+2) (T : DualCandidates X d) :
    Matches (candidate T.val) (insert ∅ (registered T.val)) := by
  have empty : (∅ : Face m)∈T.val := T.property.2.2.1 _ (by simp)
  have restore : insert ∅ (registered T.val) = T.val := Finset.insert_erase empty
  have round := forward_roundtrip dim T.property.2.2.2
  intro s
  rw [restore]
  change s∈T.val ↔ sᶜ∉ augmented (candidate T.val)
  calc
    s∈T.val ↔ s∈dual (augmented (candidate T.val)) := by rw [round]
    _ ↔ _ := mem_dual

theorem candidate_acyclic_iff (dim : m=n+d+2) (hn : 0<n) (hd : 1≤d)
    (cx : IsComplex X) (dx : HasDim X n) (vx : ∀ v : Fin m, {v}∈X)
    (T : DualCandidates X d) : Acyclic (candidate T.val) ↔ Acyclic (registered T.val) := by
  obtain ⟨_,cy,_,vy,_⟩ := forward dim hn cx dx vx T.property.1 T.property.2.1
    T.property.2.2.1 T.property.2.2.2
  apply W112.RegisteredAlexanderDual.registered_acyclic_iff_dual (candidate_matches dim T)
    (⟨0,by omega⟩ : Fin m) cy (registered_complex T.property.1) vy
  intro v
  exact Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty v,
    T.property.2.2.1 {v} (by simpa only [Finset.card_singleton] using hd)⟩

/-- Fixed-board equivalence with all old faces and the final top layer
preserved exactly. -/
theorem extension_iff_dual_tree (dim : m=n+d+2) (hn : 0<n) (hd : 1≤d)
    (cx : IsComplex X) (dx : HasDim X n) (vx : ∀ v : Fin m, {v}∈X) :
    (∃ Y : Family m, X⊆Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=n → s∈Y) ↔ ∃ T : DualCandidates X d, Acyclic (registered T.val) := by
  constructor
  · rintro ⟨Y,inc,cy,dy,ay,full⟩
    let T : DualCandidates X d := ⟨dual (augmented Y),reverse_geometry dim inc cy dy full⟩
    refine ⟨T,(candidate_acyclic_iff dim hn hd cx dx vx T).mp ?_⟩
    change Acyclic (candidate (dual (augmented Y)))
    rwa [reverse_roundtrip cy]
  · rintro ⟨T,atree⟩
    exact registered_conclusion dim hn cx dx vx T.property.1 T.property.2.1
      T.property.2.2.1 T.property.2.2.2 ((candidate_acyclic_iff dim hn hd cx dx vx T).mpr atree)

/-- The sole outstanding geometric condition in dual coordinates. -/
def DualSpanningCandidates : Prop :=
  ∀ (n m d : ℕ) (X : Family m), 0<n → 1≤d → m=n+d+2 →
    IsComplex X → HasDim X n → (∀ v : Fin m, {v}∈X) → Acyclic X →
    ∃ T : DualCandidates X d, Acyclic (registered T.val)

theorem root_iff_dual_spanning : (type_of% @OMA.S_mo_364725.main) ↔ DualSpanningCandidates := by
  constructor
  · intro root n m d X hn hd dim cx dx vx ax
    exact (extension_iff_dual_tree dim hn hd cx dx vx).mp (root n m X hn cx dx vx ax)
  · intro trees n m X hn cx dx vx ax
    by_cases small : m≤n+3
    · exact OMA.R_mo_364725_R2.small_codimension_extension small hn cx dx ax
    let d := m-(n+2)
    have dim : m=n+d+2 := by dsimp [d]; omega
    have hd : 1≤d := by omega
    exact (extension_iff_dual_tree dim hn hd cx dx vx).mpr (trees n m d X hn hd dim cx dx vx ax)

end W112.RegisteredDualTreeCriterion
