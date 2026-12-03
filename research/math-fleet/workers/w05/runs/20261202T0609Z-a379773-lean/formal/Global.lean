import Window
import PrimeBlocks

namespace A379773

theorem large_dominated (es : List ℕ) (hs : Shape es) (hc : Capped es) (hr : 17≤es.length) :
    Dominated es := by
  have hne : es ≠ [] := by intro h; simp [h] at hr
  obtain ⟨xs,e,rfl⟩ : ∃ xs e, xs++[e]=es :=
    ⟨es.dropLast,es.getLast hne,List.dropLast_concat_getLast hne⟩
  simp only [List.length_append,List.length_singleton] at hr
  by_cases h32 : xs.length+1≤32
  · exact middle_dominated xs e hs hc hr h32
  · exact far_dominated xs e hs hc (by omega) (prime_cube_gap (xs.length-14) (by omega))

end A379773
