import FourTrace

open Finset

namespace W64.PairPalette

/-- Four linear transversals hitting each pair exactly once bound the size
of a pair family containing two disjoint edges. The trace of a point
records which of the four transversals contain it. -/
theorem four_transversals_bound {V : Type*} [DecidableEq V] (F : Finset (Finset V))
    (B : Fin 4 → Finset V) (pair : ∀ e ∈ F, e.card = 2)
    (linear : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (meets : ∀ e ∈ F, ∀ i, (e ∩ B i).Nonempty)
    (sparse : ∀ e ∈ F, ∀ i, (e ∩ B i).card ≤ 1)
    {a b : Finset V} (ha : a ∈ F) (hb : b ∈ F) (separated : Disjoint a b) :
    F.card ≤ 3 := by
  classical
  let trace (v : V) := (univ : Finset (Fin 4)).filter (fun i => v ∈ B i)
  have common (u v : V) (uv : u ≠ v) : (trace u ∩ trace v).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    obtain ⟨ui,vi⟩ := mem_inter.mp hi
    obtain ⟨uj,vj⟩ := mem_inter.mp hj
    exact uv (card_le_one.mp (linear i j ne)
      u (mem_inter.mpr ⟨(mem_filter.mp ui).2,(mem_filter.mp uj).2⟩)
      v (mem_inter.mpr ⟨(mem_filter.mp vi).2,(mem_filter.mp vj).2⟩))
  have across (u v : V) (edge : ({u,v} : Finset V) ∈ F) : trace v = univ \ trace u := by
    have uv : u ≠ v := by
      intro eqn
      subst v
      have rank := pair _ edge
      simp at rank
    ext i
    simp only [trace, mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · intro vi ui
      apply uv
      exact card_le_one.mp (sparse _ edge i) u (mem_inter.mpr ⟨mem_insert_self _ _,ui⟩)
        v (mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _),vi⟩)
    · intro noU
      obtain ⟨w,hw⟩ := meets _ edge i
      obtain ⟨either,inB⟩ := mem_inter.mp hw
      rw [mem_insert, mem_singleton] at either
      rcases either with e | e
      · exact (noU (e ▸ inB)).elim
      · exact e ▸ inB
  exact four_trace_bound F trace pair common across ha hb separated

end W64.PairPalette
