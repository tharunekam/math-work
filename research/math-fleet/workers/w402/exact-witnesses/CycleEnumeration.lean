import RowCertificate
import Mathlib.Data.Finset.Dedup

namespace W402.ShortCycleBound

open SimpleGraph

/-- List the given cycle in its cyclic order, followed by all unused graph vertices. -/
theorem enumerate_cycle {V : Type*} [Fintype V] (G : SimpleGraph V) (fallback : V)
    {k : ℕ} (contained : cycleGraph k ⊑ G) :
    ∃ xs : List V, xs.Nodup ∧ xs.length = Fintype.card V ∧
      (∀ v : V, v ∈ xs) ∧
      ∀ i j : Fin k, (cycleGraph k).Adj i j → G.Adj (name xs fallback i.val) (name xs fallback j.val) := by
  classical
  obtain ⟨f⟩ := contained
  let core : List V := List.ofFn fun i : Fin k => f i
  let leftover : Finset V := Finset.univ \ core.toFinset
  let xs := core ++ leftover.toList
  have lengthCore : core.length = k := by simp [core]
  have coreDistinct : core.Nodup := by
    apply List.nodup_iff_injective_getElem.mpr
    intro i j eq
    have same : f (⟨i.val, by omega⟩ : Fin k) = f (⟨j.val, by omega⟩ : Fin k) := by
      simpa only [core, List.getElem_ofFn] using eq
    exact Fin.ext (congrArg Fin.val (f.injective same))
  have distinct : xs.Nodup := by
    refine List.nodup_append.mpr ⟨coreDistinct, leftover.nodup_toList, ?_⟩
    intro v head w tail same
    subst w
    have outside : v ∉ core.toFinset := (Finset.mem_sdiff.mp (Finset.mem_toList.mp tail)).2
    exact outside (List.mem_toFinset.mpr head)
  have complete (v : V) : v ∈ xs := by
    by_cases present : v ∈ core
    · exact List.mem_append.mpr (Or.inl present)
    · apply List.mem_append.mpr
      apply Or.inr
      apply Finset.mem_toList.mpr
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => present (List.mem_toFinset.mp h)⟩
  have all : xs.toFinset = Finset.univ := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact complete v
  have count : xs.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup distinct, all, Finset.card_univ]
  have atRing (i : Fin k) : name xs fallback i.val = f i := by
    have inside : i.val < core.length := lengthCore.symm ▸ i.isLt
    have room : i.val < xs.length := by
      change i.val < (core ++ leftover.toList).length
      rw [List.length_append]
      omega
    rw [name_at xs fallback room]
    change (core ++ leftover.toList)[i.val] = f i
    rw [List.getElem_append_left inside]
    simp only [core, List.getElem_ofFn]
  refine ⟨xs, distinct, count, complete, ?_⟩
  intro i j adjacent
  rw [atRing i, atRing j]
  exact f.toHom.map_rel' adjacent

end W402.ShortCycleBound

#print axioms W402.ShortCycleBound.enumerate_cycle
