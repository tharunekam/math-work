import ReflectedGramCore

namespace Erdos132.PackedSubword
open Erdos132.ReflectedPattern (digit)

def entry (code slot : Nat) : Nat := (code >>> (4*slot))%16

def singles (n : Nat) (ok : Nat → Bool) : Bool := (List.range n).all ok

def pairs (n : Nat) (ok : Nat → Nat → Bool) : Bool :=
  singles n (fun i => singles n (fun j => decide (j≤i) || ok i j))

def accepts (N K m l outer inner sites colors : Nat) : Bool :=
  singles m (fun i => decide (entry sites i<N)) &&
    (singles l (fun c => decide (entry colors c<K)) &&
    (pairs m (fun i j => decide (entry sites i≠entry sites j)) &&
    (pairs l (fun a b => decide (entry colors a≠entry colors b)) &&
     pairs m (fun i j => decide (digit N outer (entry sites i) (entry sites j)%K=
       entry colors (digit m inner i j%l))))))

theorem singles_spec {n : Nat} {p : Nat → Bool} (ok : singles n p=true) (i : Fin n) : p i=true :=
  List.all_eq_true.mp ok i (List.mem_range.mpr i.isLt)

theorem pairs_spec {n : Nat} {p : Nat → Nat → Bool} (ok : pairs n p=true)
    {i j : Fin n} (h : i<j) : p i j=true := by
  have both := singles_spec (singles_spec ok i) j
  have lt : i.val<j.val := h
  simpa only [show ¬ j.val≤i.val by omega,decide_false,Bool.false_or] using both

end Erdos132.PackedSubword
#print axioms Erdos132.PackedSubword.singles_spec
#print axioms Erdos132.PackedSubword.pairs_spec
