import NegativeFive
import Mathlib.Data.Finset.Sort

namespace W386NegativeFive

theorem witness_of_mono {g : W40Coloring.Coloring}
    (h : ∃ s : Finset (Fin 16), s.card = 5 ∧
      ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c → g a b c = false) :
    Nonempty (Witness g) := by
  obtain ⟨s,hs,hm⟩ := h
  let e := s.orderEmbOfFin hs
  refine ⟨⟨e, fun {_ _} h => e.strictMono h, ?_⟩⟩
  intro i j k ij jk
  exact hm _ (s.orderEmbOfFin_mem hs i) _ (s.orderEmbOfFin_mem hs j)
    _ (s.orderEmbOfFin_mem hs k) (e.strictMono ij) (e.strictMono jk)

end W386NegativeFive

