module
prelude
public import CoreShell32Base

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.CoreShell32

def Interval (p : Nat → Bool) (a b : Nat) : Prop := ∀ k, a≤k → k<b → p k = true

theorem interval_of_block {p : Nat → Bool} (a len : Nat)
    (h : (List.range len).all (fun k => p (a+k)) = true) : Interval p a (a+len) := by
  intro k hk hk'
  have same : a+(k-a) = k := by omega
  have t := List.all_eq_true.mp h (k-a) (List.mem_range.mpr (by omega))
  simpa only [same] using t

theorem interval_join {p : Nat → Bool} {a b c : Nat}
    (l : Interval p a b) (r : Interval p b c) : Interval p a c := by
  intro k h₁ h₂
  exact if h : k < b then l k h₁ h else r k (by omega) h₂

def recurrenceTest (k : Nat) : Bool := decide (f (k+2)=f k+f (k+1))

theorem first_block : Interval recurrenceTest 0 16 :=
  interval_of_block 0 16 (by decide +kernel)

theorem finite_edges : 2*root < f 355 ∧ 2*root < f 179*f 179 := by decide +kernel

#print axioms first_block
#print axioms finite_edges

end A154258.CoreShell32
