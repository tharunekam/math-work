import CoordinateThree

/-! The second-face property on an arbitrary finite cube follows by
restriction to the three axes of the individual prism. -/

namespace MathFleet.W58.CoordinatePrisms

open FaceLocalization CoordinateFaceGraph

theorem cell_update {J I : Type*} [DecidableEq J] [DecidableEq I] (p : Frame J I)
    (f : Face J) (j : J) (v : Option Bool) :
    p.cell (Function.update f j v) = Function.update (p.cell f) (p.axis j) v := by
  funext i
  by_cases hi : ∃ k, p.axis k = i
  · obtain ⟨k,hk⟩ := hi
    subst i
    by_cases h : k = j
    · subst k
      simp
    · have hne : p.axis k ≠ p.axis j := fun e => h (p.axis.injective e)
      simp [Function.update_of_ne h, Function.update_of_ne hne]
  · have hne : i ≠ p.axis j := fun h => hi ⟨j,h.symm⟩
    simp [p.cell_fixed _ hi,Function.update_of_ne hne]

theorem cell_cross {J I : Type*} [DecidableEq J] [DecidableEq I] (p : Frame J I)
    (f : Face J) (r a : J) (v : Bool) :
    p.cell (cross f r a v) = cross (p.cell f) (p.axis r) (p.axis a) v := by
  simp only [cross,cell_update]

theorem cell_recover {J I : Type*} (p : Frame J I) (f : Face I)
    (ho : ∀ i, (¬ ∃ j, p.axis j = i) → f i = some (p.origin i)) :
    p.cell (f ∘ p.axis) = f := by
  funext i
  by_cases hi : ∃ j, p.axis j = i
  · obtain ⟨j,hj⟩ := hi
    subst i
    simp
  · exact (p.cell_fixed _ hi).trans (ho i hi).symm

def triple {I : Type*} (a b r : I) (hab : a ≠ b) (har : a ≠ r) (hbr : b ≠ r) :
    Fin 3 ↪ I where
  toFun := ![a,b,r]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

theorem actual_partners {I : Type*} [Fintype I] [DecidableEq I]
    (H : SimpleGraph (Vertex I)) (ha : AllowedSquares H) : HasPartners (family H) := by
  classical
  intro f hf r v hfr
  obtain ⟨a,b,hab,habf⟩ := Finset.card_eq_two.mp ((mem_family H f).mp hf).1
  have fa : f a = none := (Finset.mem_filter.mp (show a ∈ moving f by simp [habf])).2
  have fb : f b = none := (Finset.mem_filter.mp (show b ∈ moving f by simp [habf])).2
  have har : a ≠ r := by intro he; subst a; rw [hfr] at fa; contradiction
  have hbr : b ≠ r := by intro he; subst b; rw [hfr] at fb; contradiction
  let p : Frame (Fin 3) I := ⟨triple a b r hab har hbr,fun i => (f i).getD false⟩
  let u := f ∘ p.axis
  have h0 : p.axis 0 = a := rfl
  have h1 : p.axis 1 = b := rfl
  have h2 : p.axis 2 = r := rfl
  have hrec : p.cell u = f := by
    apply cell_recover
    intro i hout
    have hma : i ≠ a := fun he => hout ⟨0,h0.trans he.symm⟩
    have hmb : i ≠ b := fun he => hout ⟨1,h1.trans he.symm⟩
    have hn : f i ≠ none := by
      intro hh
      have hmem : i ∈ moving f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
      simpa [habf,hma,hmb] using hmem
    change f i = some ((f i).getD false)
    cases he : f i <;> simp_all
  have hfu := (p.family_iff H u).mpr (hrec.symm ▸ hf)
  have hv : u 2 = some v := by change f (p.axis 2) = some v; rwa [h2]
  rcases CoordinateThree.partners (p.graph H) (p.allowed H ha) u hfu 2 v hv with hp | ⟨j,b,hj,hc⟩
  · left
    have ht := (p.family_iff H _).mp hp
    rwa [cell_update,hrec,h2] at ht
  · right
    refine ⟨p.axis j,b,hj,?_⟩
    have ht := (p.family_iff H _).mp hc
    rwa [cell_cross,hrec,h2] at ht

#print axioms actual_partners

end MathFleet.W58.CoordinatePrisms
