import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.AffineHull

private theorem odd_cycle_relation (m : ℕ) :
    2*(m : ZMod (2*m+1))+1=0 := by
  calc
    2*(m : ZMod (2*m+1))+1 = ((2*m+1 : ℕ) : ZMod (2*m+1)) := by push_cast
    _ = 0 := ZMod.natCast_self (2*m+1)

private theorem undo_doubling (m : ℕ) (x : ZMod (2*m+1)) :
    ((m : ZMod (2*m+1))+1)*(2*x)=x := by
  have inv : ((m : ZMod (2*m+1))+1)*2=1 := by linear_combination odd_cycle_relation m
  rw [← mul_assoc,inv,one_mul]

/-- For every odd order, a cyclic chord step has exactly one starting site in
each projective direction label. The label is 2i+s modulo the vertex count. -/
theorem odd_one_edge_per_direction (m : ℕ) (s v : ZMod (2*m+1)) :
    ∃! i : ZMod (2*m+1), 2*i+s=v := by
  let a : ZMod (2*m+1) := (m : ZMod (2*m+1))+1
  have inverse : 2*a=1 := by dsimp only [a]; linear_combination odd_cycle_relation m
  refine ⟨a*(v-s),?_,?_⟩
  · rw [←mul_assoc,inverse,one_mul]
    ring
  · intro z hz
    have twice : 2*z=v-s := by linear_combination hz
    calc z = a*(2*z) := (undo_doubling m z).symm
         _ = a*(v-s) := by rw [twice]

/-- Neighboring projective directions in the same outer step correspond to
two diameter edges with a common endpoint. -/
theorem odd_neighboring_edges_meet (m : ℕ) (i j : ZMod (2*m+1))
    (adjacent : 2*j+(m : ZMod (2*m+1))=2*i+m+1 ∨ 2*j+m=2*i+m-1) :
    j+m=i ∨ i+m=j := by
  have forward (u v : ZMod (2*m+1)) (step : 2*v+m=2*u+m+1) : v+m=u := by
    have equal : 2*(v+m)=2*u := by linear_combination step + odd_cycle_relation m
    calc v+m = ((m : ZMod (2*m+1))+1)*(2*(v+m)) := (undo_doubling m _).symm
         _ = ((m : ZMod (2*m+1))+1)*(2*u) := by rw [equal]
         _ = u := undo_doubling m u
  rcases adjacent with step | step
  · exact Or.inl (forward i j step)
  · exact Or.inr (forward j i (by linear_combination -step))

theorem odd_neighboring_endpoint_count (m : ℕ) (i j : ZMod (2*m+1))
    (adjacent : 2*j+(m : ZMod (2*m+1))=2*i+m+1 ∨ 2*j+m=2*i+m-1) :
    ({i,i+m,j,j+m} : Finset (ZMod (2*m+1))).card ≤ 3 := by
  classical
  have three (a b c : ZMod (2*m+1)) : ({a,b,c} : Finset (ZMod (2*m+1))).card ≤ 3 := by
    have one := Finset.card_insert_le a ({b,c} : Finset (ZMod (2*m+1)))
    have two := Finset.card_insert_le b ({c} : Finset (ZMod (2*m+1)))
    rw [Finset.card_singleton] at two
    omega
  rcases odd_neighboring_edges_meet m i j adjacent with left | right
  · apply (Finset.card_le_card (show ({i,i+m,j,j+m} : Finset (ZMod (2*m+1))) ⊆ {i,i+m,j} from ?_)).trans
      (three i (i+m) j)
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton,left] at hk ⊢
    tauto
  · apply (Finset.card_le_card (show ({i,i+m,j,j+m} : Finset (ZMod (2*m+1))) ⊆ {i,j,j+m} from ?_)).trans
      (three i j (j+m))
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton,right] at hk ⊢
    tauto

end Erdos132.AffineHull
#print axioms Erdos132.AffineHull.odd_one_edge_per_direction
#print axioms Erdos132.AffineHull.odd_neighboring_edges_meet
#print axioms Erdos132.AffineHull.odd_neighboring_endpoint_count
