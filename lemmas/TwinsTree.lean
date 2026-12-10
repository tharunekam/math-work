import ClassifierStripRename

/-! # Two rooted radius-three trees
In the short case leaf zero of one tree is depth-two vertex zero of
the other tree. The remaining indices agree with the C++ enumeration.
-/
namespace Cage70.Twins

open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

def leaf (short : Bool) (u : Fin 12) : Fin 35 :=
  if short && u == 0 then 4 else Fin.ofNat 35 (10 + u.val)

structure Trees (short : Bool) (R : Inc) : Prop where
  one : ∀ (s : Bool) (i : Fin 3), side R s 0 (Fin.ofNat 35 (1 + i.val)) = true
  two : ∀ (s : Bool) (i : Fin 6),
    side R (!s) (Fin.ofNat 35 (1 + i.val / 2)) (Fin.ofNat 35 (4 + i.val)) = true
  three : ∀ (s : Bool) (i : Fin 12),
    side R s (Fin.ofNat 35 (4 + i.val / 2)) (leaf short i) = true
  remote : ∀ (s : Bool) (i : Fin 3), (short = false ∨ i ≠ 0) →
    distant (side R s) 0 (Fin.ofNat 35 (1 + i.val))

end Cage70.Twins
