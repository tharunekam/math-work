module
public import Mathlib.Data.Nat.Fib.Basic
@[expose] public section

namespace A154258.GapWitnesses


private def data : List (Nat × Nat × Nat × Nat) := [
  (2,2,3,2),(3,2,2,3),(2,2,2,3),(3,2,4,3),(2,2,4,3),(2,3,3,4),
  (3,2,2,4),(2,2,2,4),(2,2,3,4),(2,2,4,4),(3,2,5,4),(2,2,5,4),
  (5,4,3,5),(4,4,2,5),(3,4,2,5),(2,4,2,5),(2,4,3,5),(2,4,4,5),
  (4,3,2,5),(5,2,2,5),(2,3,2,5),(2,3,3,5),(3,2,2,5),(2,2,2,5),
  (2,2,3,5),(2,2,4,5),(3,2,5,5),(2,2,5,5),(4,2,6,5),(3,2,6,5),
  (2,2,6,5),(6,5,2,6),(2,3,7,5),(6,5,4,6),(5,5,2,6),(6,5,5,6),
  (4,5,2,6),(3,5,2,6),(2,5,2,6),(3,5,4,6),(2,5,4,6),(3,5,5,6),
  (2,5,5,6),(6,5,7,6),(7,4,4,6),(2,4,10,2),(7,4,5,6),(6,4,2,6),
  (4,5,7,6),(6,4,4,6),(5,4,2,6),(6,4,5,6),(4,4,2,6),(3,4,2,6),
  (2,4,2,6),(5,3,2,6),(2,4,4,6),(4,3,2,6),(5,2,2,6),(2,3,2,6),
  (4,2,2,6),(3,2,2,6),(2,2,2,6),(3,2,4,6),(2,2,4,6),(3,2,5,6),
  (2,2,5,6),(5,3,7,6),(3,4,10,5),(4,3,7,6),(5,2,7,6),(2,3,7,6),
  (4,2,7,6),(3,2,7,6),(2,2,7,6),(5,3,8,6),(3,2,10,5),(4,3,8,6),
  (5,2,8,6),(2,3,8,6),(4,2,8,6),(3,2,8,6),(2,2,8,6),(9,2,10,6),
  (8,6,2,7),(8,6,3,7),(8,6,4,7),(2,2,11,2),(8,6,5,7),(10,5,2,7),
  (4,5,10,6),(8,6,6,7),(7,6,2,7),(7,6,3,7),(7,6,4,7),(2,2,11,4),
  (7,6,5,7)]

private def chosen (d : Nat) : Nat × Nat × Nat × Nat := (data[d-1]?).getD (0,0,0,0)

def Witness (d s t b u : Nat) : Prop :=
  2≤s ∧ 2≤t ∧ 2≤b ∧ 2≤u ∧ (Nat.fib s%2=1 ∨ Nat.fib t%2=1) ∧
    (Nat.fib b%2=1 ∨ Nat.fib u%2=1) ∧ Nat.fib s+Nat.fib t^2+d=Nat.fib b+Nat.fib u^2

private instance (d s t b u : Nat) : Decidable (Witness d s t b u) := by
  unfold Witness
  infer_instance

private def check (d : Nat) : Bool :=
  let w := chosen d
  decide (Witness d w.1 w.2.1 w.2.2.1 w.2.2.2)

private def allThrough : Nat → Bool
  | 0 => true
  | n+1 => allThrough n && check (n+1)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem verified : allThrough 97=true := by decide

private theorem select (n d : Nat) (hd : 0<d) (le : d≤n) (h : allThrough n=true) : check d=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a : allThrough n=true ∧ check (n+1)=true := Bool.and_eq_true_iff.mp h
    by_cases endpt : d=n+1
    · exact endpt ▸ a.2
    · exact ih (by omega) a.1

theorem below {d : Nat} (hd : 0<d) (hlt : d<98) : ∃ s t b u, Witness d s t b u := by
  have a := select 97 d hd (by omega) verified
  let w := chosen d
  exact ⟨w.1,w.2.1,w.2.2.1,w.2.2.2,of_decide_eq_true a⟩

#print axioms below
end A154258.GapWitnesses
