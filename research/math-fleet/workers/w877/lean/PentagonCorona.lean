import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace PentagonCorona

open SimpleGraph

/-- The Boolean tag is false on the pentagon and true on its pendant leaves. -/
abbrev Vertex (k : ℕ) := (Fin k × Fin 5) × Bool

def graph (k : ℕ) : SimpleGraph (Vertex k) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (u.1.1 = v.1.1 ∧ u.2 = false ∧ v.2 = false ∧ (cycleGraph 5).Adj u.1.2 v.1.2)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h, htag⟩ | ⟨h, hu, hv, he⟩
    · exact Or.inl ⟨h.symm, Ne.symm htag⟩
    · exact Or.inr ⟨h.symm, hv, hu, he.symm⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, htag⟩ | ⟨_, _, _, he⟩
    · exact htag rfl
    · exact (cycleGraph 5).loopless.irrefl _ he⟩

def markedPentagon {k : ℕ} (j : Fin k) : Copy (cycleGraph 5) (graph k) where
  toHom :=
    { toFun := fun x => ((j, x), false)
      map_rel' := fun h => Or.inr ⟨rfl, rfl, rfl, h⟩ }
  injective' := fun _ _ h => congrArg (fun v : Vertex k => v.1.2) h

theorem markedPentagons_disjoint {k : ℕ} {i j : Fin k} (hij : i ≠ j) (x y : Fin 5) :
    markedPentagon i x ≠ markedPentagon j y :=
  fun h => hij (congrArg (fun v : Vertex k => v.1.1) h)

def leafSet (k : ℕ) : Set (Vertex k) := {v | v.2 = true}

/-- Deleting all the marked copies leaves precisely the vertices with the leaf tag. -/
theorem mem_leafSet_iff_avoids {k : ℕ} (v : Vertex k) :
    v ∈ leafSet k ↔ ∀ j : Fin k, ∀ x : Fin 5, v ≠ markedPentagon j x := by
  rcases v with ⟨⟨j, x⟩, b⟩
  cases b with
  | false =>
    constructor
    · intro h
      change false = true at h
      cases h
    · intro h
      exact (h j x rfl).elim
  | true =>
    constructor
    · intro _ i y h
      have he : true = false := congrArg (fun v : Vertex k => v.2) h
      cases he
    · intro _
      rfl

theorem leafSet_independent (k : ℕ) : (graph k).IsIndepSet (leafSet k) := by
  intro u hu v hv _ h
  change u.2 = true at hu
  change v.2 = true at hv
  rcases h with ⟨_, htag⟩ | ⟨_, hcore, _, _⟩
  · exact htag (hu.trans hv.symm)
  · exact Bool.noConfusion (hu.symm.trans hcore)

/-- At most one vertex of a pendant edge can belong to an independent set. -/
theorem independent_card_le {k : ℕ} {s : Finset (Vertex k)}
    (hs : (graph k).IsIndepSet (s : Set (Vertex k))) : s.card ≤ 5 * k := by
  classical
  have hinj : Function.Injective (fun u : s => u.val.1) := by
    intro u v h
    apply Subtype.ext
    apply Prod.ext h
    by_contra htag
    have hne : u.val ≠ v.val := fun e => htag (congrArg Prod.snd e)
    exact hs u.property v.property hne (Or.inl ⟨h, htag⟩)
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective _ hinj

private def leafEmbedding (k : ℕ) : (Fin k × Fin 5) ↪ Vertex k :=
  ⟨fun x => (x, true), fun _ _ h => congrArg Prod.fst h⟩

theorem indepNum_graph (k : ℕ) : (graph k).indepNum = 5 * k := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := graph k)
    rw [← hs.card_eq]
    exact independent_card_le hs.isIndepSet
  · let s := Finset.univ.map (leafEmbedding k)
    have hsub : (s : Set (Vertex k)) ⊆ leafSet k := by
      intro u hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hu
      rfl
    have hs : (graph k).IsIndepSet (s : Set (Vertex k)) := by
      intro u hu v hv hne
      exact leafSet_independent k (hsub hu) (hsub hv) hne
    simpa [s, Nat.mul_comm] using hs.card_le_indepNum

private def leafEquiv (k : ℕ) : leafSet k ≃ Fin k × Fin 5 where
  toFun u := u.val.1
  invFun x := ⟨(x, true), rfl⟩
  left_inv u := by
    apply Subtype.ext
    exact Prod.ext rfl (show u.val.2 = true from u.property).symm
  right_inv _ := rfl

/-- The full induced graph on the surviving leaves has the same independence number. -/
theorem indepNum_after_deletion (k : ℕ) :
    ((graph k).induce (leafSet k)).indepNum = 5 * k := by
  classical
  have hc : Fintype.card (leafSet k) = 5 * k := by
    simpa [Nat.mul_comm] using Fintype.card_congr (leafEquiv k)
  rw [← hc]
  apply le_antisymm
  · obtain ⟨s, hs⟩ :=
      SimpleGraph.exists_isNIndepSet_indepNum (G := (graph k).induce (leafSet k))
    rw [← hs.card_eq]
    exact s.card_le_univ
  · have hs : ((graph k).induce (leafSet k)).IsIndepSet
        ((Finset.univ : Finset (leafSet k)) : Set (leafSet k)) := by
      intro u _ v _ hne h
      have hne' : u.val ≠ v.val := fun e => hne (Subtype.ext e)
      exact leafSet_independent k u.property v.property hne' h
    simpa using hs.card_le_indepNum

theorem deleting_marked_pentagons_preserves_indepNum (k : ℕ) :
    ((graph k).induce (leafSet k)).indepNum = (graph k).indepNum := by
  rw [indepNum_after_deletion, indepNum_graph]

#print axioms PentagonCorona.markedPentagons_disjoint
#print axioms PentagonCorona.mem_leafSet_iff_avoids
#print axioms PentagonCorona.leafSet_independent
#print axioms PentagonCorona.independent_card_le
#print axioms PentagonCorona.indepNum_graph
#print axioms PentagonCorona.indepNum_after_deletion
#print axioms PentagonCorona.deleting_marked_pentagons_preserves_indepNum

end PentagonCorona


/-! The only simple cycles in a pentagon corona of length four or five
are the five core vertices of an individual block. -/

namespace PentagonCorona

open SimpleGraph

private theorem block_of_adj {k : ℕ} {x y : Vertex k} (h : (graph k).Adj x y) :
    x.1.1 = y.1.1 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact congrArg Prod.fst h
  · exact h

private theorem core_of_two_neighbors {k : ℕ} {x y z : Vertex k}
    (hxy : (graph k).Adj x y) (hxz : (graph k).Adj x z) (hne : y ≠ z) :
    x.2 = false := by
  rcases x with ⟨a, bx⟩
  rcases y with ⟨b, by'⟩
  rcases z with ⟨c, bz⟩
  cases bx <;> cases by' <;> cases bz <;> simp_all [graph]

private theorem core_of_cycle_copy {k n : ℕ} (f : Copy (cycleGraph n) (graph k))
    (two : ∀ i : Fin n, ∃ j l : Fin n,
      j ≠ l ∧ (cycleGraph n).Adj i j ∧ (cycleGraph n).Adj i l) (i : Fin n) :
    (f i).2 = false := by
  obtain ⟨j, l, hne, hj, hl⟩ := two i
  exact core_of_two_neighbors (f.toHom.map_adj hj) (f.toHom.map_adj hl)
    (fun he => hne (f.injective he))

private theorem core_edge {k : ℕ} {x y : Vertex k}
    (hx : x.2 = false) (hy : y.2 = false) (hxy : (graph k).Adj x y) :
    (cycleGraph 5).Adj x.1.2 y.1.2 := by
  rcases hxy with ⟨_, hne⟩ | ⟨_, _, _, h⟩
  · exact (hne (hx.trans hy.symm)).elim
  · exact h

private theorem four_step_return (a b c d : Fin 5) :
    (cycleGraph 5).Adj a b → (cycleGraph 5).Adj b c →
    (cycleGraph 5).Adj c d → (cycleGraph 5).Adj d a → a = c ∨ b = d := by
  revert a b c d
  decide

/-- A disjoint union of pentagon coronas contains no copy of the four-cycle. -/
theorem no_four_cycle (k : ℕ) : ¬ (cycleGraph 4).IsContained (graph k) := by
  rintro ⟨f⟩
  have core := core_of_cycle_copy f (by decide)
  have e {i j : Fin 4} (h : (cycleGraph 4).Adj i j) :
      (graph k).Adj (f i) (f j) := f.toHom.map_adj h
  have e01 := e (i := 0) (j := 1) (by decide)
  have e12 := e (i := 1) (j := 2) (by decide)
  have e23 := e (i := 2) (j := 3) (by decide)
  have e30 := e (i := 3) (j := 0) (by decide)
  rcases four_step_return _ _ _ _
      (core_edge (core 0) (core 1) e01) (core_edge (core 1) (core 2) e12)
      (core_edge (core 2) (core 3) e23) (core_edge (core 3) (core 0) e30) with h | h
  · have he : f 0 = f 2 := Prod.ext
      (Prod.ext ((block_of_adj e01).trans (block_of_adj e12)) h) ((core 0).trans (core 2).symm)
    exact (by decide : (0 : Fin 4) ≠ 2) (f.injective he)
  · have he : f 1 = f 3 := Prod.ext
      (Prod.ext ((block_of_adj e12).trans (block_of_adj e23)) h) ((core 1).trans (core 3).symm)
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective he)

/-- Every copy of the five-cycle uses exactly the five core vertices of one block. -/
theorem five_cycle_core {k : ℕ} (f : Copy (cycleGraph 5) (graph k)) :
    ∃ b : Fin k, ∀ x : Vertex k, x ∈ Set.range (fun i => f i) ↔
      x.1.1 = b ∧ x.2 = false := by
  have core := core_of_cycle_copy f (by decide)
  have step {i j : Fin 5} (h : (cycleGraph 5).Adj i j) :
      (f i).1.1 = (f j).1.1 := block_of_adj (f.toHom.map_adj h)
  have h10 := step (i := 1) (j := 0) (by decide)
  have h21 := step (i := 2) (j := 1) (by decide)
  have h34 := step (i := 3) (j := 4) (by decide)
  have h40 := step (i := 4) (j := 0) (by decide)
  have block (i : Fin 5) : (f i).1.1 = (f 0).1.1 := by
    fin_cases i
    · rfl
    · exact h10
    · exact h21.trans h10
    · exact h34.trans h40
    · exact h40
  have inj : Function.Injective (fun i : Fin 5 => (f i).1.2) := by
    intro i j hij
    apply f.injective
    exact Prod.ext (Prod.ext ((block i).trans (block j).symm) hij) ((core i).trans (core j).symm)
  refine ⟨(f 0).1.1, ?_⟩
  intro x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨block i, core i⟩
  · rintro ⟨hb, hc⟩
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective inj x.1.2
    exact ⟨i, Prod.ext (Prod.ext ((block i).trans hb.symm) hi) ((core i).trans hc.symm)⟩

end PentagonCorona

#print axioms PentagonCorona.no_four_cycle
#print axioms PentagonCorona.five_cycle_core
