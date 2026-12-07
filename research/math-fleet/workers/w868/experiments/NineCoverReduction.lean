import W868Draft.CriticalSupportBound
import W868Draft.ThirteenIndependentFour
import Mathlib.Combinatorics.Pigeonhole

namespace W868.NineCover

open SimpleGraph
universe u

def HasCover {X : Type u} (G : SimpleGraph X) (n : Nat) : Prop :=
  ∃ C : Finset X, C.card ≤ n ∧ ∀ x y, G.Adj x y → x ∈ C ∨ y ∈ C

private theorem cover_of_stable {X : Type u} [Fintype X] (G : SimpleGraph X) (S : Finset X)
    (size : Fintype.card X ≤ S.card + 9) (stable : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) :
    HasCover G 9 := by
  classical
  refine ⟨Sᶜ,?_,?_⟩
  · rw [Finset.card_compl]
    omega
  · intro x y adj
    by_cases mem : x ∈ S
    · exact Or.inr (Finset.mem_compl.mpr (fun hy => stable x mem y hy adj))
    · exact Or.inl (Finset.mem_compl.mpr mem)

theorem cover_through_twelve {X : Type u} [Fintype X] (G : SimpleGraph X)
    (order : Fintype.card X ≤ 12) (v : X) (c : X → Fin 4)
    (valid : ∀ x y, x ≠ v → y ≠ v → G.Adj x y → c x ≠ c y) : HasCover G 9 := by
  classical
  by_cases tiny : Fintype.card X ≤ 9
  · exact ⟨Finset.univ,by simpa using tiny,fun x _ _ => Or.inl (Finset.mem_univ x)⟩
  let U := Finset.univ.erase v
  have hU : U.card=Fintype.card X-1 := by simp [U,Finset.card_erase_of_mem]
  have large : (Finset.univ : Finset (Fin 4)).card * 2 < U.card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,_,hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=c) (fun x (_ : x ∈ U) => Finset.mem_univ (c x)) large
  let S := U.filter fun x => c x = i
  change 2 < S.card at hi
  apply cover_of_stable G S (by omega)
  intro x hx y hy adj
  obtain ⟨xU,xc⟩ := Finset.mem_filter.mp hx
  obtain ⟨yU,yc⟩ := Finset.mem_filter.mp hy
  exact valid x y (Finset.mem_erase.mp xU).1 (Finset.mem_erase.mp yU).1 adj (xc.trans yc.symm)

/-- Checking all obstructions with a nine-vertex cover suffices for the
unrestricted 28-edge lower bound on finite graphs. -/
theorem four_colour_of_cover_nine
    (bounded : ∀ {Y : Type u} [Fintype Y] (H : SimpleGraph Y), H.CliqueFree 4 →
      Nat.card H.edgeSet ≤ 28 → HasCover H 9 → H.Colorable 4)
    {X : Type u} [Fintype X] (G : SimpleGraph X) (free : G.CliqueFree 4)
    (cap : Nat.card G.edgeSet ≤ 28) : G.Colorable 4 := by
  classical
  by_contra hard
  obtain ⟨S,noK,cost,size,bad,deletions,v,_,_⟩ :=
    W868.CriticalBlocks.exists_critical_support_le_thirteen G free cap hard
  let H := G.induce (S : Set X)
  apply bad
  apply bounded H noK cost
  by_cases h12 : Fintype.card S ≤ 12
  · obtain ⟨c,off,_⟩ := deletions v
    exact cover_through_twelve H h12 v c off
  · have h13 : Fintype.card S = 13 := by omega
    have low (x : S) : 4 ≤ Nat.card (H.neighborSet x) := by
      obtain ⟨_,_,_,deg⟩ := deletions x
      exact deg
    obtain ⟨T,card,stable⟩ := W868.ThirteenIndependent.independent_four H h13 noK low cost
    have fits : Fintype.card S ≤ T.card+9 := by simpa only [h13,card] using (show (13 : Nat) ≤ 4+9 from by decide)
    exact cover_of_stable H T fits stable

end W868.NineCover

#print axioms W868.NineCover.cover_through_twelve
#print axioms W868.NineCover.four_colour_of_cover_nine
