module
prelude
public import PairWindowBudget
public import Init.ByCases
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos41.SumIncidencePaths
open CubicWindowPacking

/-- The inner vertices are (left, right) for a three-edge path from x to y. -/
def Valid (P : Nat → Prop) (x y : Nat) (p : Nat × Nat) : Prop :=
  P (x+p.2) ∧ P (p.1+p.2) ∧ P (p.1+y) ∧ p.1≠x ∧ p.2≠y

def ticket (x y : Nat) (p : Nat × Nat) : Row :=
  if x+p.2 ≤ p.1+y then ⟨x+p.2,p.1+y,p.1+p.2⟩
  else ⟨p.1+y,x+p.2,p.1+p.2⟩

def orientation (x y : Nat) (p : Nat × Nat) : Nat :=
  if x+p.2 ≤ p.1+y then 0 else 1

private theorem ticket_valid (P : Nat → Prop) (x y : Nat) (p : Nat × Nat)
    (hp : Valid P x y p) : PairWindowBudget.Valid P (ticket x y p) := by
  rcases hp with ⟨ha,hb,hc,hx,hy⟩
  by_cases h : x+p.2 ≤ p.1+y
  · simp only [ticket,if_pos h,PairWindowBudget.Valid]
    exact ⟨ha,hc,hb,h,by omega,by omega⟩
  · simp only [ticket,if_neg h,PairWindowBudget.Valid]
    exact ⟨hc,ha,hb,by omega,by omega,by omega⟩

private theorem ticket_value (x y : Nat) (p : Nat × Nat) :
    (ticket x y p).signedValue=(x : Int)+y := by
  by_cases h : x+p.2 ≤ p.1+y
  · simp only [ticket,if_pos h,Row.signedValue]
    omega
  · simp only [ticket,if_neg h,Row.signedValue]
    omega

theorem fixed_orientation (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    (x y : Nat) (p q : Nat × Nat) (hp : Valid P x y p) (hq : Valid P x y q)
    (same : orientation x y p=orientation x y q) : p=q := by
  have eqr := PairWindowBudget.injective P hP _ _
    (ticket_valid P x y p hp) (ticket_valid P x y q hq)
    ((ticket_value x y p).trans (ticket_value x y q).symm)
  have ex := congrArg Row.x eqr
  have ey := congrArg Row.y eqr
  by_cases h : x+p.2 ≤ p.1+y
  · by_cases k : x+q.2 ≤ q.1+y
    · simp only [ticket,if_pos h,if_pos k] at ex ey
      apply Prod.ext <;> omega
    · simp [orientation,h,k] at same
  · by_cases k : x+q.2 ≤ q.1+y
    · simp [orientation,h,k] at same
    · simp only [ticket,if_neg h,if_neg k] at ex ey
      apply Prod.ext <;> omega

/-- Up to two nonbacktracking length-three paths may share fixed endpoints
in an additive incidence graph, even when several edges have the same sum. -/
theorem at_most_two (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    (x y : Nat) (paths : List (Nat × Nat)) (distinct : paths.Nodup)
    (valid : ∀ p∈paths, Valid P x y p) : paths.length≤2 := by
  have codes : (paths.map (orientation x y)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro p q hp hq hne he
    exact hne (fixed_orientation P hP x y p q (valid p hp) (valid q hq) he)
  have covered : (paths.map (orientation x y)) ⊆ List.range 2 := by
    intro t ht
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
    apply List.mem_range.mpr
    by_cases h : x+p.2 ≤ p.1+y <;> simp [orientation,h]
  simpa only [List.length_map,List.length_range] using codes.length_le_of_subset covered

end Erdos41.SumIncidencePaths
#print axioms Erdos41.SumIncidencePaths.fixed_orientation
#print axioms Erdos41.SumIncidencePaths.at_most_two
