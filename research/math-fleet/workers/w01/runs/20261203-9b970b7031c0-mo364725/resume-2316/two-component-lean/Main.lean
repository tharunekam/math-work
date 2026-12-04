import Classification
import Survivor

namespace W01MO364725.TwoComponent

noncomputable def actualSpan (m : Nat) : Submodule ℚ Space := Submodule.span ℚ (relation '' actual m)

theorem actual_class {t : List Int} (h : t ∈ actual survivor) :
    relation t ∈ ([0,r₁,-r₁,r₂,-r₂,r₃,-r₃,r₄,-r₄] : List Space) := by
  obtain ⟨⟨a,b,c,d,e,f,rfl⟩,ht⟩ := h
  have hp := List.perm_insertionSort (· ≤ ·) (tetra a b c d e f)
  have hsort := survivor_class _ (actual_mem a b c d e f) ((fits_perm _ hp).trans ht)
  have he : relation (ordered a b c d e f) = relation (tetra a b c d e f) := (hp.map oneFace).sum_eq
  rw [← he]
  exact hsort

private theorem exhibited (a b c d e f : Fin 5) (r : Space) (p : List Int)
    (ho : ordered a b c d e f = p) (hp : relation p = r) (hf : fits survivor p = true) :
    r ∈ relation '' actual survivor := by
  have h := List.perm_insertionSort (· ≤ ·) (tetra a b c d e f)
  refine ⟨tetra a b c d e f,⟨⟨a,b,c,d,e,f,rfl⟩,?_⟩,?_⟩
  · have hs : fits survivor (ordered a b c d e f) = true := by rw [ho]; exact hf
    exact (fits_perm survivor h).symm.trans hs
  · exact ((h.map oneFace).sum_eq).symm.trans ((congrArg relation ho).trans hp)

theorem four_genuine :
    r₁ ∈ relation '' actual survivor ∧ r₂ ∈ relation '' actual survivor ∧
    r₃ ∈ relation '' actual survivor ∧ r₄ ∈ relation '' actual survivor :=
  ⟨exhibited _ _ _ _ _ _ _ _ actual_templates.1 physicalRow8 (by decide),
   exhibited _ _ _ _ _ _ _ _ actual_templates.2.1 physicalRow16 (by decide),
   exhibited _ _ _ _ _ _ _ _ actual_templates.2.2.1 physicalRow10 (by decide),
   exhibited _ _ _ _ _ _ _ _ actual_templates.2.2.2 physicalRow5 (by decide)⟩

private theorem off {z : Array Int} (h : supported survivor z = true) (i : Nat)
    (hi : i ∈ indices) (ht : selected survivor i = false) : (z[i]! : Int) = 0 := by
  simpa [ht] using List.all_eq_true.mp h i hi

/-- All rational kernel vectors encoded by supported integer coordinates
belong to the span for the surviving mask. The same statement after clearing
denominators covers arbitrary supported rational vectors. -/
theorem survivor_full_span (z : Array Int) (hs : supported survivor z = true)
    (hp : physical z = (0,0)) : embed z ∈ actualSpan survivor := by
  have hindices : indices = [0,1,2,3,4,5,6,7,8,9,10,11] := by decide
  have z0 := off hs 0 (by decide) (by decide)
  have z2 := off hs 2 (by decide) (by decide)
  have z4 := off hs 4 (by decide) (by decide)
  have z5 := off hs 5 (by decide) (by decide)
  have z6 := off hs 6 (by decide) (by decide)
  have z11 := off hs 11 (by decide) (by decide)
  let q (i : Nat) : ℚ := ((z[i]! : Int) : ℚ)
  have he : embed z = q 9 • unit 9 + q 1 • unit 1 + q 7 • unit 7 +
      q 3 • unit 3 + q 10 • unit 10 + q 8 • unit 8 := by
    simp [embed,hindices,q,unit,Finsupp.smul_single,z0,z2,z4,z5,z6,z11]
    abel
  have hhx := congrArg Prod.fst hp
  have hhy := congrArg Prod.snd hp
  norm_num [physical,hindices,tvec,types,z0,z2,z4,z5,z6,z11] at hhx hhy
  have hx : 2*q 9+q 7+q 3+2*q 10+2*q 8=0 := by
    dsimp only [q]
    exact_mod_cast (show 2*(z[9]! : Int)+z[7]!+z[3]!+2*z[10]!+2*z[8]! = 0 by omega)
  have hy : 2*q 1+2*q 7-2*q 3+q 10-q 8=0 := by
    dsimp only [q]
    exact_mod_cast (show 2*(z[1]! : Int)+2*z[7]!-2*z[3]!+z[10]!-z[8]! = 0 by omega)
  rw [he,survivor_generates _ _ _ _ _ _ hx hy]
  obtain ⟨h1,h2,h3,h4⟩ := four_genuine
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1))
          (Submodule.smul_mem _ _ (Submodule.subset_span h2))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span h3)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span h4)

theorem finite_classification (m : Nat) (hm : m < 4096) (hc : candidate m = true) :
    (∀ z : Array Int, supported m z = true → physical z = (0,0) → embed z ∈ actualSpan m)
      ↔ m = survivor :=
  ⟨unique_support m hm hc, fun h => h ▸ survivor_full_span⟩

#print axioms exhibited
#print axioms off
#print axioms actual_class
#print axioms four_genuine
#print axioms survivor_full_span
#print axioms finite_classification

end W01MO364725.TwoComponent
