import Mathlib

/-! Abstract endpoint and pair-slot implications for the two coverage-nine residual profiles.
The physical incidence dictionary and its translation remain separate mathematical inputs. -/
namespace MO364725.Resume.EighteenNineClosure

def chosenVertices (c : Fin 3) : Finset (Fin 4) :=
  if c = 0 then {1, 2, 3} else if c = 1 then {0, 2, 3} else {0, 1}

theorem singleton_missing_vertices :
    ∀ w v : Fin 3, ((chosenVertices w) \ chosenVertices v).card ≤ 2 := by
  decide

theorem distinct_pairs_not_in_two {α : Type*} [DecidableEq α]
    (P Q U : Finset α) (hp : P.card = 2) (hq : Q.card = 2)
    (hP : P ⊆ U) (hQ : Q ⊆ U) (hu : U.card ≤ 2) (hne : P ≠ Q) : False := by
  have eP : P = U := Finset.eq_of_subset_of_card_le hP (by omega)
  have eQ : Q = U := Finset.eq_of_subset_of_card_le hQ (by omega)
  exact hne (eP.trans eQ.symm)

theorem two_exceptional_pairs_impossible (w v : Fin 3)
    (P Q : Finset (Fin 4)) (hp : P.card = 2) (hq : Q.card = 2)
    (hP : P ⊆ chosenVertices w \ chosenVertices v)
    (hQ : Q ⊆ chosenVertices w \ chosenVertices v) (hne : P ≠ Q) : False :=
  distinct_pairs_not_in_two P Q _ hp hq hP hQ (singleton_missing_vertices w v) hne

def allPairs : Finset (Finset (Fin 4)) :=
  {{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}}

def internalPairs (c : Fin 3) : Finset (Finset (Fin 4)) :=
  if c = 0 then {{1,2}, {1,3}, {2,3}}
  else if c = 1 then {{0,2}, {0,3}, {2,3}}
  else {{0,1}}

theorem missing_group_edges_x :
    allPairs \ (internalPairs 1 ∪ internalPairs 2) =
      ({{1,2}, {1,3}} : Finset (Finset (Fin 4))) := by decide

theorem missing_group_edges_y :
    allPairs \ (internalPairs 0 ∪ internalPairs 2) =
      ({{0,2}, {0,3}} : Finset (Finset (Fin 4))) := by decide

theorem distinct_required_slots {α : Type*} [DecidableEq α]
    (p q : α) (S : Finset α) (hne : p ≠ q)
    (hp : p ∈ S) (hq : q ∈ S) (hcap : S.card ≤ 1) : False := by
  have hsub : ({p,q} : Finset α) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · simpa [h] using hp
    · simpa [h] using hq
  have hle := Finset.card_le_card hsub
  have htwo : ({p,q} : Finset α).card = 2 := by simp [hne]
  omega

end MO364725.Resume.EighteenNineClosure
