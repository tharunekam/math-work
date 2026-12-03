import FiniteSearch
import FiniteStarts

namespace A379773

theorem finite_of_coverage (oracle : ℕ → ℕ → Bool)
    (hOracle : ∀ x y, oracle x y = true → ∃ w, Admissible w ∧ value w < x ∧ y ≤ score w)
    (hCoverage : ∀ (r : ℕ), 1≤r → r≤16 → ∀ (h : ℕ), 2≤h → h≤(capBounds r)[r-1]! →
      FiniteBox.search oracle h (capBounds r).dropLast.reverse [] h = true)
    (es : List ℕ) (hs : Shape es) (hc : Capped es) (h16 : es.length≤16)
    (hb : 293388480000 < value (es++[1])) : Dominated es := by
  have hne : es ≠ [] := by rintro rfl; simp [Shape] at hs
  obtain ⟨xs,e,rfl⟩ : ∃xs e,xs++[e]=es := ⟨es.dropLast,es.getLast hne,List.dropLast_concat_getLast hne⟩
  let r := xs.length+1
  have hr : (xs++[e]).length = r := by simp [r]
  have h1 : 1≤r := by dsimp [r]; omega
  rw [hr] at h16
  have hlim := capBounds_length r h1 h16
  have hvec := finite_capped_forall₂ (xs++[e]) hc (hr ▸ h1) (hr ▸ h16)
  rw [hr] at hvec
  have ht : FiniteBox.LE xs (capBounds r).dropLast := by
    have hh := List.forall₂_take xs.length hvec
    rw [List.dropLast_eq_take,hlim]
    simpa [r] using hh
  have he2 := hs.2.1 e (by simp)
  have hh := List.forall₂_iff_get.mp hvec |>.2 xs.length (by simp) (by rw [hlim]; dsimp [r]; omega)
  have idx : r-1<(capBounds r).length := by rw [hlim]; omega
  have heu : e≤(capBounds r)[r-1]! := by
    simp only [List.get_eq_getElem,List.getElem_append_right le_rfl,Nat.sub_self,
      List.getElem_cons_zero] at hh
    simpa [r,List.getElem?_eq_getElem (show xs.length<(capBounds r).length by rw [hlim]; dsimp [r]; omega)] using hh
  have hpass := hCoverage r h1 h16 e he2 heu
  have hpair := List.pairwise_append.mp hs.1
  have hsort : xs.reverse.Pairwise (· ≤ ·) := List.pairwise_reverse.mpr hpair.1
  have hemin : ∀ a∈xs.reverse,e≤a := fun a ha => hpair.2.2 a (List.mem_reverse.mp ha) e (by simp)
  apply (by simpa only [List.reverse_reverse,List.append_nil] using
    (FiniteBox.search_sound hOracle (FiniteBox.le_reverse ht) hsort hemin
      (by simpa using hs) (by simpa using hb) hpass))

end A379773
