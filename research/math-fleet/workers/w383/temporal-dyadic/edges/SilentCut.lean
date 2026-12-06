import Init

namespace Rule30SilentCut
def rot (x : Nat) := (2*x)%65536 ||| (x >>> 15)
def green : Nat → Nat
  | 0 => 1
  | u+1 => let x:=green u; x ^^^ (rot x ^^^ rot (rot x))
def mask16 (a w t : Nat) :=
  (List.range 16).foldl (fun v u => v ^^
    (w.testBit ((t+u)%16) && (green (15-u)).testBit ((t+16-a%16)%16))) false

theorem left_zero (t : Fin 16) :
    ((mask16 53452 52512 t ^^ mask16 53452 27638 t) ^^ mask16 53453 27638 t)=false := by
  revert t
  decide +kernel

theorem right_zero (t : Fin 16) :
    ((mask16 5 52428 t ^^ mask16 5 46260 t) ^^ mask16 6 46260 t)=false := by
  revert t
  decide +kernel

end Rule30SilentCut
#print axioms Rule30SilentCut.left_zero
#print axioms Rule30SilentCut.right_zero
