module
prelude
public import Init

@[expose] public section
namespace Erdos41.GapWindowHits

/-- A sequence crossing a level with increments at most B visits the next
interval of length B. The result retains the location of the visit. -/
theorem hit (a : Nat → Nat) (lo steps B y : Nat) (start : a lo ≤ y)
    (finish : y < a (lo+steps))
    (bounded : ∀ i, lo ≤ i → i < lo+steps → a (i+1) ≤ a i+B) :
    ∃ j, lo<j ∧ j≤lo+steps ∧ y<a j ∧ a j≤y+B := by
  induction steps generalizing lo with
  | zero => simp at finish; omega
  | succ n ih =>
    by_cases immediate : y < a (lo+1)
    · have b := bounded lo (Nat.le_refl _) (by omega)
      exact ⟨lo+1,by omega,by omega,immediate,by omega⟩
    · have stop : y < a ((lo+1)+n) := by
        simpa only [Nat.add_assoc,Nat.add_comm 1 n] using finish
      obtain ⟨j,h₁,h₂,h₃,h₄⟩ := ih (lo+1) (by omega) stop
        (fun i hi hj => bounded i (by omega) (by omega))
      exact ⟨j,by omega,by omega,h₃,h₄⟩

/-- Integer cells of a common width give distinct row values and hence distinct
indices. This is the per-pair counting step in the signed window estimate. -/
theorem disjoint_hits (a : Nat → Nat) (lo steps B y n : Nat)
    (start : a lo ≤ y) (finish : y+n*B ≤ a (lo+steps)) (positive : 0<B)
    (bounded : ∀ i, lo ≤ i → i < lo+steps → a (i+1) ≤ a i+B) :
    ∃ pick : Fin n → Nat,
      (∀ t, lo<pick t ∧ pick t≤lo+steps ∧
        y+t.val*B < a (pick t) ∧ a (pick t) ≤ y+(t.val+1)*B) ∧
      (∀ t u, t.val<u.val → a (pick t) < a (pick u)) := by
  have cell (t : Fin n) : ∃ j, lo<j ∧ j≤lo+steps ∧
      y+t.val*B < a j ∧ a j≤y+(t.val+1)*B := by
    have rise := Nat.mul_lt_mul_of_pos_right t.isLt positive
    obtain ⟨j,h₁,h₂,h₃,h₄⟩ := hit a lo steps B (y+t.val*B) (by omega) (by omega) bounded
    exact ⟨j,h₁,h₂,h₃,by simpa [Nat.add_mul,Nat.add_assoc] using h₄⟩
  let pick (t : Fin n) := Classical.choose (cell t)
  have hp (t : Fin n) := Classical.choose_spec (cell t)
  refine ⟨pick,hp,?_⟩
  intro t u htu
  have dis := Nat.mul_le_mul_right B (show t.val+1≤u.val by omega)
  have left := (hp t).2.2.2
  have right := (hp u).2.2.1
  change a (Classical.choose (cell t)) < a (Classical.choose (cell u))
  omega

end Erdos41.GapWindowHits
#print axioms Erdos41.GapWindowHits.disjoint_hits
