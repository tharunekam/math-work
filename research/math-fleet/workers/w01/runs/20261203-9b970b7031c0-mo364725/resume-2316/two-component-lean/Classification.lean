import Semantics
import Coverage

namespace W01MO364725.TwoComponent

def actual (m : Nat) : Set (List Int) :=
  {t | (∃ a b c d e f : Fin 5, t = tetra a b c d e f) ∧ fits m t = true}

theorem eval_perm (w : Array Int) {s t : List Int} (h : s.Perm t) : evalW w s = evalW w t :=
  (h.map (term w)).sum_eq

theorem fits_perm (m : Nat) {s t : List Int} (h : s.Perm t) : fits m s = fits m t := by
  apply Bool.eq_iff_iff.mpr
  simp only [fits,List.all_eq_true]
  exact ⟨fun hs x hx => hs x (h.mem_iff.mpr hx), fun ht x hx => ht x (h.mem_iff.mp hx)⟩

/-- Every excluded determinant candidate misses a rational kernel vector
even using all genuine tetrahedron rows consistent with its full face support. -/
theorem excluded_actual_span (m : Nat) (hm : m < 4096) (hc : candidate m = true)
    (hne : m ≠ survivor) :
    ∃ z : Array Int, supported m z = true ∧ physical z = (0,0) ∧
      embed z ∉ Submodule.span ℚ (relation '' actual m) := by
  obtain ⟨w,z,hs,hp,hn,hall⟩ := excluded_certificate m hm hc hne
  refine ⟨z,hs,hp,detected_outside_span w z _ hn ?_⟩
  rintro _ ⟨⟨a,b,c,d,e,f,rfl⟩,ht⟩
  have h := List.perm_insertionSort (· ≤ ·) (tetra a b c d e f)
  have hf : fits m (ordered a b c d e f) = true := (fits_perm m h).trans ht
  exact (eval_perm w h).symm.trans (hall _ (actual_mem a b c d e f) hf)

theorem unique_support (m : Nat) (hm : m < 4096) (hc : candidate m = true)
    (hspan : ∀ z : Array Int, supported m z = true → physical z = (0,0) →
        embed z ∈ Submodule.span ℚ (relation '' actual m)) : m = survivor := by
  by_contra h
  obtain ⟨z,hs,hp,hout⟩ := excluded_actual_span m hm hc h
  exact hout (hspan z hs hp)

#print axioms eval_perm
#print axioms fits_perm
#print axioms excluded_actual_span
#print axioms unique_support

end W01MO364725.TwoComponent
