import OMAReductions.R_Erdos64_erdos_64_R4
import Mathlib

namespace W141

open SimpleGraph

/-- Interpret a numerical vertex name. Every name used in a witness is in range. -/
def named {V : Type*} (xs : List V) (fallback : V) (i : ℕ) : V :=
  (xs[i]?).getD fallback

theorem named_injective_on_indices {V : Type*} {xs : List V} (hx : xs.Nodup)
    (fallback : V) {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length)
    (h : named xs fallback i = named xs fallback j) : i = j := by
  have eq : xs.get ⟨i, hi⟩ = xs.get ⟨j, hj⟩ := by
    simpa [named, getElem?_eq_getElem hi, getElem?_eq_getElem hj, List.get_eq_getElem] using h
  exact congrArg Fin.val (hx.injective_get eq)

/-- A simple path on four or eight named vertices forbids the closing edge in a graph
with neither cycle. Only witness vertices and edges enter the argument. -/
theorem no_closing_edge {V : Type*} (G : SimpleGraph V)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h8 : ¬ cycleGraph 8 ⊑ G)
    {xs : List V} (hx : xs.Nodup) (fallback : V)
    (p : List ℕ) (hne : p ≠ []) (hlen : p.length = 4 ∨ p.length = 8)
    (hd : p.Nodup) (bound : ∀ i ∈ p, i < xs.length)
    (chain : p.IsChain (fun i j => G.Adj (named xs fallback i) (named xs fallback j))) :
    ¬ G.Adj (named xs fallback (p.head hne)) (named xs fallback (p.getLast hne)) := by
  intro closing
  let f := named xs fallback
  have mapped : (p.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ hd
    intro i j hi hj hij heq
    exact hij (named_injective_on_indices hx fallback (bound i hi) (bound j hj) heq)
  have ring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G (p.map f)
    (by rw [List.length_map]; omega) mapped ((List.isChain_map f).mpr chain)
    (fun h => by simpa only [List.getLast_map, List.head_map] using closing.symm)
  rw [List.length_map] at ring
  rcases hlen with h | h
  · rw [h] at ring
    exact h4 ring
  · rw [h] at ring
    exact h8 ring

end W141
