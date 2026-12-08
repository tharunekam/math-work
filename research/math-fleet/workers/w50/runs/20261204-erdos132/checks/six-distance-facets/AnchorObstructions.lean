import PackedSubword

namespace Erdos132.AnchorObstructions

open Erdos132.ReflectedPattern (Certificate checked)
open Erdos132.PackedSubword (accepts)

structure Inclusion where
  n : Nat
  outer : Nat
  sites : Nat
  colors : Nat

structure Obstruction where
  m : Nat
  k : Nat
  cert : Certificate
  inclusions : List Inclusion

def Obstruction.valid (b : Obstruction) : Bool :=
  checked b.m b.k b.cert && b.inclusions.all fun a =>
    accepts a.n 5 b.m b.k a.outer b.cert.word a.sites a.colors

theorem checked_of_valid (b : Obstruction) (ok : b.valid=true) : checked b.m b.k b.cert=true :=
  (Bool.and_eq_true_iff.mp ok).1

theorem accepts_of_valid (b : Obstruction) (ok : b.valid=true)
    (a : Inclusion) (member : a∈b.inclusions) :
    accepts a.n 5 b.m b.k a.outer b.cert.word a.sites a.colors=true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 a member

end Erdos132.AnchorObstructions
#print axioms Erdos132.AnchorObstructions.checked_of_valid
#print axioms Erdos132.AnchorObstructions.accepts_of_valid
