import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Tactic

namespace RestoredLinkBudgets
open Finset

variable {V : Type*} [DecidableEq V]

/-- A tetrahedron-free family omits a face of every four-set. -/
theorem missingFace (F : Finset (Finset V))
    (safe : ¬ F.ContainsCompleteHypergraph 3 4)
    (a b c d : V) (distinct : ({a,b,c,d} : Finset V).card = 4)
    (abc : ({a,b,c} : Finset V) ∈ F) (abd : ({a,b,d} : Finset V) ∈ F)
    (acd : ({a,c,d} : Finset V) ∈ F) (bcd : ({b,c,d} : Finset V) ∈ F) : False := by
  apply safe
  refine ⟨{a,b,c,d}, distinct, ?_⟩
  intro T hT
  obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp hT
  have face (S : Finset V) (le : T ⊆ S) (three : S.card ≤ 3) (mem : S ∈ F) : T ∈ F := by
    have eqn : T = S := Finset.eq_of_subset_of_card_le le (by omega)
    simpa [eqn] using mem
  have small (i j k : V) : ({i,j,k} : Finset V).card ≤ 3 := by
    calc
      _ ≤ ({j,k} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({k} : Finset V).card + 1) + 1 := by
        exact Nat.add_le_add_right (Finset.card_insert_le j {k}) 1
      _ = 3 := by simp
  by_cases ah : a ∈ T
  · by_cases bh : b ∈ T
    · by_cases ch : c ∈ T
      · have dh : d ∉ T := by
          intro dh
          have included : ({a,b,c,d} : Finset V) ⊆ T := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          have impossible := Finset.card_le_card included
          omega
        refine face {a,b,c} ?_ (small a b c) abc
        intro z hz
        have hz' := sub hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
        aesop
      · refine face {a,b,d} ?_ (small a b d) abd
        intro z hz
        have hz' := sub hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
        aesop
    · refine face {a,c,d} ?_ (small a c d) acd
      intro z hz
      have hz' := sub hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
      aesop
  · refine face {b,c,d} ?_ (small b c d) bcd
    intro z hz
    have hz' := sub hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
    aesop

def edgeBit (F : Finset (Finset V)) (a b c : V) : ℕ :=
  if ({a,b,c} : Finset V) ∈ F then 1 else 0

/-- Each restored link omits an edge of an old ordinary triple. -/
theorem triangleBudget (F : Finset (Finset V)) (safe : ¬ F.ContainsCompleteHypergraph 3 4)
    (x i j k : V) (distinct : ({x,i,j,k} : Finset V).card = 4)
    (old : ({i,j,k} : Finset V) ∈ F) :
    edgeBit F x i j + edgeBit F x i k + edgeBit F x j k ≤ 2 := by
  have forbidden := missingFace F safe x i j k distinct
  by_cases a : ({x,i,j} : Finset V) ∈ F <;>
    by_cases b : ({x,i,k} : Finset V) ∈ F <;>
    by_cases c : ({x,j,k} : Finset V) ∈ F <;> simp_all [edgeBit]

def linkSum (F : Finset (Finset V)) (x y i j : V) : ℕ :=
  edgeBit F x i j + edgeBit F y i j

theorem jointTriangle (F : Finset (Finset V)) (safe : ¬ F.ContainsCompleteHypergraph 3 4)
    (x y i j k : V) (hx : ({x,i,j,k} : Finset V).card = 4)
    (hy : ({y,i,j,k} : Finset V).card = 4) (old : ({i,j,k} : Finset V) ∈ F) :
    linkSum F x y i j + linkSum F x y i k + linkSum F x y j k ≤ 4 := by
  have h₁ := triangleBudget F safe x i j k hx old
  have h₂ := triangleBudget F safe y i j k hy old
  unfold linkSum
  omega

theorem commonPair (F : Finset (Finset V)) (safe : ¬ F.ContainsCompleteHypergraph 3 4)
    (x y i j : V) (distinct : ({x,y,i,j} : Finset V).card = 4)
    (hi : ({x,y,i} : Finset V) ∈ F) (hj : ({x,y,j} : Finset V) ∈ F) :
    linkSum F x y i j ≤ 1 := by
  have forbidden := missingFace F safe x y i j distinct hi hj
  by_cases a : ({x,i,j} : Finset V) ∈ F <;>
    by_cases b : ({y,i,j} : Finset V) ∈ F <;> simp_all [linkSum, edgeBit]

end RestoredLinkBudgets
