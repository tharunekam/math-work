import PhysicalConicGramCore

namespace Erdos132.ConicGram

def linInteger (L : Linear) (x y d : Int) : Int := L.a*x+L.b*y+L.c*d
def quadInteger (Q : Quadratic) (x y : Int) : Int :=
  Q.a*x*x+Q.b*x*y+Q.c*y*y+Q.d*x+Q.e*y+Q.f

def gradX (F : Family) : Int :=
  2*F.quad.a*F.base.1+F.quad.b*F.base.2+F.quad.d
def gradY (F : Family) : Int :=
  F.quad.b*F.base.1+2*F.quad.c*F.base.2+F.quad.e

def resultant (F : Family) : Int :=
  F.quad.a*gradY F*gradY F-F.quad.b*gradX F*gradY F+F.quad.c*gradX F*gradX F

def degenerates (F : Family) (x y d : Int) : Bool :=
  (List.range 5).any (fun i=>
    let z:=linInteger (line F i) x y d
    decide (z=0) || (List.range i).any (fun j=>decide (z=linInteger (line F j) x y d)))

def properParam (F : Family) : Bool :=
  let x:=F.base.1
  let y:=F.base.2
  let c:=F.quad.c
  decide (0<F.scale ∧ quadInteger F.quad x y=0 ∧ c≠0 ∧ resultant F≠0) &&
    degenerates F x y 1 && degenerates F (x*c) (y*c-gradY F) c

end Erdos132.ConicGram
