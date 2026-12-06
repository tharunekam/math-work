import PackingLemmas
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

namespace PentagonCorona

open SimpleGraph

/-- A finite carrier covered by a remainder and a list of bounded finite regions. -/
private theorem card_le_list_cover {V I : Type*} (S R : Finset V)
    (indices : List I) (region : I → Finset V) (L : ℕ)
    (sizes : ∀ i ∈ indices, (region i).card ≤ L)
    (cover : ∀ x ∈ S, x ∈ R ∨ ∃ i ∈ indices, x ∈ region i) :
    S.card ≤ indices.length * L + R.card := by
  classical
  induction indices generalizing R with
  | nil =>
    have sub : S ⊆ R := by
      intro x hx
      simpa using cover x hx
    simpa using Finset.card_le_card sub
  | cons i tail ih =>
    have first := sizes i (by simp)
    have tailSizes : ∀ j ∈ tail, (region j).card ≤ L :=
      fun j hj => sizes j (List.mem_cons_of_mem i hj)
    have tailCover : ∀ x ∈ S, x ∈ R ∪ region i ∨ ∃ j ∈ tail, x ∈ region j := by
      intro x hx
      rcases cover x hx with inR | ⟨j, hj, member⟩
      · exact Or.inl (Finset.mem_union.mpr (Or.inl inR))
      · rcases List.mem_cons.mp hj with rfl | inTail
        · exact Or.inl (Finset.mem_union.mpr (Or.inr member))
        · exact Or.inr ⟨j, inTail, member⟩
    have bound := ih (R ∪ region i) tailSizes tailCover
    have unionBound := Finset.card_union_le R (region i)
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- The closed neighborhood of one pentagon, restricted to the carrier. -/
noncomputable def pentagonRegion {V : Type*} (G : SimpleGraph V)
    (S : Finset V) (f : Copy (cycleGraph 5) G) : Finset V := by
  classical
  exact S.filter (fun x => ¬ outsidePentagon G f x)

/-- A pairwise anticomplete packing with a pentagon-free remainder and an upper
bound on the total cost of its closed-neighborhood deletions. -/
theorem exists_counted_anticomplete_packing {V : Type*} (G : SimpleGraph V)
    (S : Finset V) (L : ℕ)
    (sizes : ∀ f : Copy (cycleGraph 5) G, (∀ i, f i ∈ S) →
      (pentagonRegion G S f).card ≤ L) :
    ∃ P : List (Copy (cycleGraph 5) G), ∃ R : Finset V,
      P.Pairwise (fun f g => ∀ i, outsidePentagon G f (g i)) ∧
      (∀ f ∈ P, ∀ i, f i ∈ S) ∧
      (∀ x, x ∈ R ↔ x ∈ S ∧ ∀ f ∈ P, outsidePentagon G f x) ∧
      ¬ (cycleGraph 5).IsContained (G.induce (R : Set V)) ∧
      S.card ≤ P.length * L + R.card := by
  classical
  obtain ⟨P, R, separated, located, residual, free⟩ :=
    exists_anticomplete_pentagon_remainder G S
  refine ⟨P, R, separated, located, residual, free, ?_⟩
  apply card_le_list_cover S R P (pentagonRegion G S) L
  · exact fun f hf => sizes f (located f hf)
  · intro x hx
    by_cases kept : x ∈ R
    · exact Or.inl kept
    · right
      by_contra uncovered
      apply kept
      refine (residual x).mpr ⟨hx, ?_⟩
      intro f hf
      by_contra blocked
      apply uncovered
      exact ⟨f, hf, Finset.mem_filter.mpr ⟨hx, blocked⟩⟩

private theorem next_on_pentagon (i : Fin 5) : (cycleGraph 5).Adj i (i + 1) := by
  fin_cases i <;> decide

private theorem two_steps_distinct (i : Fin 5) : i ≠ (i + 1) + 1 := by
  fin_cases i <;> decide

/-- A pentagon whose vertices have degree at most D has at most 5(D−1)
vertices in its closed neighborhood, including the pentagon itself. -/
theorem pentagonRegion_card_le_five_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (D : ℕ)
    (f : Copy (cycleGraph 5) G) (degreeBound : ∀ i, G.degree (f i) ≤ D) :
    (pentagonRegion G S f).card ≤ 5 * (D - 1) := by
  classical
  let piece (i : Fin 5) := (G.neighborFinset (f i)).erase (f (i + 1))
  let indices := (Finset.univ : Finset (Fin 5)).toList
  have indexMem (i : Fin 5) : i ∈ indices := by simp [indices]
  have sizes (i : Fin 5) : (piece i).card ≤ D - 1 := by
    have nextMem : f (i + 1) ∈ G.neighborFinset (f i) :=
      (G.mem_neighborFinset _ _).mpr (f.toHom.map_adj (next_on_pentagon i))
    dsimp only [piece]
    rw [Finset.card_erase_of_mem nextMem, G.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (degreeBound i) 1
  have cover : ∀ x ∈ pentagonRegion G S f,
      x ∈ (∅ : Finset V) ∨ ∃ i ∈ indices, x ∈ piece i := by
    intro x hx
    right
    by_cases core : ∃ j, f j = x
    · obtain ⟨j, rfl⟩ := core
      refine ⟨j + 1, indexMem _, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
      · exact fun equal => two_steps_distinct j (f.injective equal)
      · exact (G.mem_neighborFinset _ _).mpr (f.toHom.map_adj (next_on_pentagon j)).symm
    · have blocked : ¬ outsidePentagon G f x := (Finset.mem_filter.mp hx).2
      have adjacent : ∃ i, G.Adj (f i) x := by
        by_contra none
        apply blocked
        intro j
        exact ⟨fun equal => core ⟨j, equal⟩, fun edge => none ⟨j, edge⟩⟩
      obtain ⟨i, edge⟩ := adjacent
      exact ⟨i, indexMem i, Finset.mem_erase.mpr
        ⟨fun equal => core ⟨i + 1, equal.symm⟩, (G.mem_neighborFinset _ _).mpr edge⟩⟩
  have count := card_le_list_cover (pentagonRegion G S f) ∅ indices piece (D - 1)
    (fun i _ => sizes i) cover
  simpa [indices] using count

end PentagonCorona

#print axioms PentagonCorona.exists_counted_anticomplete_packing
#print axioms PentagonCorona.pentagonRegion_card_le_five_degree
