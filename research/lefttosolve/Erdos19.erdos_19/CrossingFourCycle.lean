import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

namespace W64.PairPalette

open Finset

/-- Two distinct vertices on each side of a complete crossing family determine four
distinct supports in cyclic order. Each support has two neighbors in the selected
cycle, and the opposite supports have no common endpoint. -/
theorem exists_crossing_four_cycle {V : Type*} [DecidableEq V] (P : Finset (Finset V))
    (B C : Finset V) (dis : Disjoint B C) (bsize : 1 < B.card) (csize : 1 < C.card)
    (full : ∀ u ∈ B, ∀ v ∈ C, ({u,v} : Finset V) ∈ P) :
    ∃ e : Fin 4 → Finset V, Function.Injective e ∧ (∀ i, e i ∈ P) ∧
      ¬ (e 0 ∩ e 2).Nonempty ∧ ¬ (e 1 ∩ e 3).Nonempty ∧
      ∀ i, ∃ j k : Fin 4, j ≠ k ∧ i ≠ j ∧ i ≠ k ∧
        (e i ∩ e j).Nonempty ∧ (e i ∩ e k).Nonempty := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp bsize
  obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp csize
  have sep {u v : V} (hu : u ∈ B) (hv : v ∈ C) : u ≠ v := by
    rintro rfl
    exact disjoint_left.mp dis hu hv
  have pairEq (u s v t : V) (hu : u ∈ B) (hs : s ∈ B) (hv : v ∈ C) (ht : t ∈ C) :
      ({u,v} : Finset V) = {s,t} ↔ u = s ∧ v = t := by
    constructor
    · intro eqn
      have l : u ∈ ({s,t} : Finset V) := eqn ▸ mem_insert_self u {v}
      have r : v ∈ ({s,t} : Finset V) := eqn ▸ (by simp : v ∈ ({u,v} : Finset V))
      exact ⟨(mem_insert.mp l).resolve_right (fun h => sep hu ht (mem_singleton.mp h)),
        mem_singleton.mp ((mem_insert.mp r).resolve_left (sep hs hv).symm)⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  have opposite (u v s t : V) (us : u ≠ s) (ut : u ≠ t) (vs : v ≠ s) (vt : v ≠ t) :
      ¬ (({u,v} : Finset V) ∩ {s,t}).Nonempty := by
    rintro ⟨x,hx⟩
    obtain ⟨l,r⟩ := mem_inter.mp hx
    simp only [mem_insert,mem_singleton] at l r
    rcases l with rfl | rfl
    · exact r.elim us ut
    · exact r.elim vs vt
  let row : Fin 4 → V := ![a,a,b,b]
  let col : Fin 4 → V := ![c,d,d,c]
  have row_mem (i : Fin 4) : row i ∈ B := by fin_cases i <;> assumption
  have col_mem (i : Fin 4) : col i ∈ C := by fin_cases i <;> assumption
  let e (i : Fin 4) : Finset V := {row i,col i}
  have row_hit (i : Fin 4) : row i ∈ e i := mem_insert_self _ _
  have col_hit (i : Fin 4) : col i ∈ e i := mem_insert_of_mem (mem_singleton_self _)
  refine ⟨e, ?_, fun i => full _ (row_mem i) _ (col_mem i),
    opposite a c b d ab (sep ha hd) (sep hb hc).symm cd,
    opposite a d b c ab (sep ha hc) (sep hb hd).symm cd.symm, ?_⟩
  · intro i j h
    obtain ⟨sameRow,sameCol⟩ := (pairEq _ _ _ _ (row_mem i) (row_mem j)
      (col_mem i) (col_mem j)).mp h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (ab sameRow).elim
      | exact (ab sameRow.symm).elim
      | exact (cd sameCol).elim
      | exact (cd sameCol.symm).elim
  · intro i
    fin_cases i
    · exact ⟨1,3,by decide,by decide,by decide,
        ⟨a,mem_inter.mpr ⟨row_hit 0,row_hit 1⟩⟩, ⟨c,mem_inter.mpr ⟨col_hit 0,col_hit 3⟩⟩⟩
    · exact ⟨0,2,by decide,by decide,by decide,
        ⟨a,mem_inter.mpr ⟨row_hit 1,row_hit 0⟩⟩, ⟨d,mem_inter.mpr ⟨col_hit 1,col_hit 2⟩⟩⟩
    · exact ⟨1,3,by decide,by decide,by decide,
        ⟨d,mem_inter.mpr ⟨col_hit 2,col_hit 1⟩⟩, ⟨b,mem_inter.mpr ⟨row_hit 2,row_hit 3⟩⟩⟩
    · exact ⟨0,2,by decide,by decide,by decide,
        ⟨c,mem_inter.mpr ⟨col_hit 3,col_hit 0⟩⟩, ⟨b,mem_inter.mpr ⟨row_hit 3,row_hit 2⟩⟩⟩

end W64.PairPalette
