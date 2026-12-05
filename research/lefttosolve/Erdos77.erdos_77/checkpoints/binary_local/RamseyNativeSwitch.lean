import RamseySwitchParity
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos77NativeSwitch

open Erdos77TripleEnergy (total)
open Erdos77HadamardSwitch (color degree odd_equal_degrees)
open scoped BigOperators

/-- A Seidel switch on labeled vertices reverses exactly the crossing
adjacencies of its Boolean partition. -/
def Switches {V : Type*} (G H : SimpleGraph V) (s : V → Bool) : Prop :=
  ∀i j, i≠j → (H.Adj i j ↔ if s i=s j then G.Adj i j else ¬G.Adj i j)

private theorem total_fin (n : ℕ) (v : ℕ → ℤ) : total n v=∑ i : Fin n, v i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [Fin.sum_univ_castSucc]; exact congrArg (fun x => x+v n) ih

private def bits {n : ℕ} (s : Fin n → Bool) (i : ℕ) : Bool := if h : i<n then s ⟨i,h⟩ else false

private def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : ℕ) : Bool :=
  if hi : i<n then if hj : j<n then decide (G.Adj ⟨i,hi⟩ ⟨j,hj⟩) else false else false

private theorem degree_matches {n : ℕ} (a : ℕ → ℕ → Bool) (f : ℕ → Bool)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (match_adj : ∀i j : Fin n, i≠j → color a f i.val j.val=decide (H.Adj i j)) (i : Fin n) :
    degree n n a f true i.val=(H.degree i:ℤ) := by
  classical
  have card : Finset.univ.filter (H.Adj i)=H.neighborFinset i := by ext j; simp
  rw [←SimpleGraph.card_neighborFinset_eq_degree,←card,←Finset.sum_boole]
  unfold degree
  rw [total_fin]
  apply Finset.sum_congr rfl
  intro j _
  by_cases same : i=j
  · subst j; simp
  · have ne : i.val≠j.val := fun e => same (Fin.eq_of_val_eq e)
    rw [match_adj i j same]
    simp [i.isLt,Nat.ne_of_lt i.isLt,Nat.ne_of_lt j.isLt,ne]

private theorem switch_coordinates {n : ℕ} (G H : SimpleGraph (Fin n)) (s : Fin n → Bool)
    (switch : Switches G H s) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ∃ (a : ℕ → ℕ → Bool) (g : ℕ → Bool), (∀i : Fin n, g i.val=s i) ∧
      (∀i : Fin n, degree n n a (fun _ => false) true i.val=(G.degree i:ℤ)) ∧
      (∀i : Fin n, degree n n a g true i.val=(H.degree i:ℤ)) := by
  let a:=adjacency G
  have left (i j : Fin n) (_ : i≠j) : color a (fun _ => false) i.val j.val=decide (G.Adj i j) := by
    simp [color,a,adjacency,i.isLt,j.isLt]
  have right (i j : Fin n) (ne : i≠j) : color a (bits s) i.val j.val=decide (H.Adj i j) := by
    have h:=switch i j ne
    simp only [color,a,bits,adjacency,dif_pos i.isLt,dif_pos j.isLt]
    by_cases adj : G.Adj i j <;> cases pi : s i <;> cases pj : s j <;> simp_all
  exact ⟨a,bits s,fun i => by simp [bits,i.isLt],degree_matches a _ G left,degree_matches a _ H right⟩

/-- Exact parity transport for a Seidel switch of an arbitrary labeled
Mathlib graph. When the order is odd, changes of vertex-degree parity
identify the two switching classes up to exchanging their labels. -/
theorem switch_degree_parity {n : ℕ} (G H : SimpleGraph (Fin n)) (s : Fin n → Bool)
    (switch : Switches G H s) [DecidableRel G.Adj] [DecidableRel H.Adj] (i j : Fin n) :
    (((G.degree i:ℤ)-H.degree i)%2=((G.degree j:ℤ)-H.degree j)%2) ↔ n%2=0 ∨ s i=s j := by
  obtain ⟨a,g,sg,gl,hr⟩:=switch_coordinates G H s switch
  simpa only [gl i,hr i,gl j,hr j,Bool.false_xor,sg i,sg j] using
    Erdos77HadamardSwitch.degree_change_parity n a (fun _ => false) g i.val j.val i.isLt j.isLt

/-- In odd order, a degree-preserving Seidel switch fixes the entire labeled
native SimpleGraph. The switch can be either of the two constant bit maps. -/
theorem odd_equal_graphs {n : ℕ} (odd : n%2=1) (G H : SimpleGraph (Fin n)) (s : Fin n → Bool)
    (switch : Switches G H s) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (same_degree : ∀i, G.degree i=H.degree i) : H=G := by
  ext i j
  by_cases ne : i=j
  · subst j; simp
  · have part:=(switch_degree_parity G H s switch i j).mp (by simp [same_degree])
    have side : s i=s j := part.resolve_left (by omega)
    simpa [side] using switch i j ne

end Erdos77NativeSwitch

#print axioms Erdos77NativeSwitch.switch_degree_parity
#print axioms Erdos77NativeSwitch.odd_equal_graphs
