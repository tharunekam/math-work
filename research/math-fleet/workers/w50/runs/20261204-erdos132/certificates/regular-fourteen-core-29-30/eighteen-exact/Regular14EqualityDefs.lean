import Regular14OffsetData

namespace Erdos132.RegularFourteenEqualityField

open RegularFourteenOffsets
open RegularFourteenOffsets.Cubic

/-- Coordinates of a+b·h with h²=2+T and T³−T²−2T+1=0. -/
instance : Inhabited Cubic := ⟨constant 0⟩

abbrev Elem := Cubic × Cubic

def generatorCoeff : Cubic := ⟨0,1,0⟩
def squareCoeff : Cubic := ⟨2,1,0⟩
def econst (n : Int) : Elem := (constant n, constant 0)
def embed (a : Cubic) : Elem := (a,constant 0)
def eadd (x y : Elem) : Elem := (add x.1 y.1,add x.2 y.2)
def eneg (x : Elem) : Elem := (neg x.1,neg x.2)
def esub (x y : Elem) : Elem := eadd x (eneg y)
def emul (x y : Elem) : Elem :=
  (add (mul x.1 y.1) (mul squareCoeff (mul x.2 y.2)),
   add (mul x.1 y.2) (mul x.2 y.1))
def enorm (x : Elem) : Int := (sub (sq x.1) (mul squareCoeff (sq x.2))).norm

abbrev Form := Elem × Elem

def resultant (q d : Elem) (s : Form) := esub (eadd (emul s.1 s.1) (emul q (emul s.1 s.2))) (emul d (emul s.2 s.2))

def diff (s t : Form) : Form := (esub s.1 t.1,esub s.2 t.2)
def numerator (u den : Elem) (s : Form) := eadd (emul den s.1) (emul u s.2)


end Erdos132.RegularFourteenEqualityField
