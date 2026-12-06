module
prelude
public import SevenPairObstructions

@[expose] public section
namespace Erdos41.AbsoluteB3Obstructions
open PrefixTransplant

/-- All primitive ordered homogeneous sum relations between two and three
summands. Each constructor names its signed coefficients in increasing
order of the sites. The largest coefficient always has positive sign. -/
inductive Forbidden (P : Nat → Prop) : Prop where
  | plus1_minus3_plus2 (x1 x2 x3 : Nat) :
      P x1 → P x2 → P x3 → x1<x2 → x2<x3 → x3+x3+x1=x2+x2+x2 → Forbidden P
  | plus1_minus2_plus1 (x1 x2 x3 : Nat) :
      P x1 → P x2 → P x3 → x1<x2 → x2<x3 → x3+x1=x2+x2 → Forbidden P
  | plus2_minus3_plus1 (x1 x2 x3 : Nat) :
      P x1 → P x2 → P x3 → x1<x2 → x2<x3 → x3+x1+x1=x2+x2+x2 → Forbidden P
  | minus1_plus2_minus2_plus1 (x1 x2 x3 x4 : Nat) :
      P x1 → P x2 → P x3 → P x4 → x1<x2 → x2<x3 → x3<x4 → x4+x2+x2=x1+x3+x3 → Forbidden P
  | plus1_minus3_plus1_plus1 (x1 x2 x3 x4 : Nat) :
      P x1 → P x2 → P x3 → P x4 → x1<x2 → x2<x3 → x3<x4 → x4+x3+x1=x2+x2+x2 → Forbidden P
  | plus1_minus2_minus1_plus2 (x1 x2 x3 x4 : Nat) :
      P x1 → P x2 → P x3 → P x4 → x1<x2 → x2<x3 → x3<x4 → x4+x4+x1=x2+x2+x3 → Forbidden P
  | plus1_minus1_minus2_plus2 (x1 x2 x3 x4 : Nat) :
      P x1 → P x2 → P x3 → P x4 → x1<x2 → x2<x3 → x3<x4 → x4+x4+x1=x2+x3+x3 → Forbidden P
  | plus1_minus1_minus1_plus1 (x1 x2 x3 x4 : Nat) :
      P x1 → P x2 → P x3 → P x4 → x1<x2 → x2<x3 → x3<x4 → x4+x1=x2+x3 → Forbidden P
  | plus1_plus1_minus3_plus1 (x1 x2 x3 x4 : Nat) :
      P x1 → P x2 → P x3 → P x4 → x1<x2 → x2<x3 → x3<x4 → x4+x2+x1=x3+x3+x3 → Forbidden P
  | plus2_minus2_minus1_plus1 (x1 x2 x3 x4 : Nat) :
      P x1 → P x2 → P x3 → P x4 → x1<x2 → x2<x3 → x3<x4 → x4+x1+x1=x2+x2+x3 → Forbidden P
  | plus2_minus1_minus2_plus1 (x1 x2 x3 x4 : Nat) :
      P x1 → P x2 → P x3 → P x4 → x1<x2 → x2<x3 → x3<x4 → x4+x1+x1=x2+x3+x3 → Forbidden P
  | minus1_plus1_plus1_minus2_plus1 (x1 x2 x3 x4 x5 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5+x3+x2=x1+x4+x4 → Forbidden P
  | minus1_plus2_minus1_minus1_plus1 (x1 x2 x3 x4 x5 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5+x2+x2=x1+x3+x4 → Forbidden P
  | plus1_minus2_minus1_plus1_plus1 (x1 x2 x3 x4 x5 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5+x4+x1=x2+x2+x3 → Forbidden P
  | plus1_minus2_plus1_minus1_plus1 (x1 x2 x3 x4 x5 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5+x3+x1=x2+x2+x4 → Forbidden P
  | plus1_minus1_minus2_plus1_plus1 (x1 x2 x3 x4 x5 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5+x4+x1=x2+x3+x3 → Forbidden P
  | plus1_minus1_minus1_minus1_plus2 (x1 x2 x3 x4 x5 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5+x5+x1=x2+x3+x4 → Forbidden P
  | plus1_minus1_plus1_minus2_plus1 (x1 x2 x3 x4 x5 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5+x3+x1=x2+x4+x4 → Forbidden P
  | plus1_plus1_minus2_minus1_plus1 (x1 x2 x3 x4 x5 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5+x2+x1=x3+x3+x4 → Forbidden P
  | plus1_plus1_minus1_minus2_plus1 (x1 x2 x3 x4 x5 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5+x2+x1=x3+x4+x4 → Forbidden P
  | plus2_minus1_minus1_minus1_plus1 (x1 x2 x3 x4 x5 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5+x1+x1=x2+x3+x4 → Forbidden P
  | minus1_plus1_plus1_minus1_minus1_plus1 (x1 x2 x3 x4 x5 x6 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → P x6 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5<x6 → x6+x3+x2=x1+x4+x5 → Forbidden P
  | plus1_minus1_minus1_minus1_plus1_plus1 (x1 x2 x3 x4 x5 x6 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → P x6 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5<x6 → x6+x5+x1=x2+x3+x4 → Forbidden P
  | plus1_minus1_minus1_plus1_minus1_plus1 (x1 x2 x3 x4 x5 x6 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → P x6 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5<x6 → x6+x4+x1=x2+x3+x5 → Forbidden P
  | plus1_minus1_plus1_minus1_minus1_plus1 (x1 x2 x3 x4 x5 x6 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → P x6 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5<x6 → x6+x3+x1=x2+x4+x5 → Forbidden P
  | plus1_plus1_minus1_minus1_minus1_plus1 (x1 x2 x3 x4 x5 x6 : Nat) :
      P x1 → P x2 → P x3 → P x4 → P x5 → P x6 → x1<x2 → x2<x3 → x3<x4 → x4<x5 → x5<x6 → x6+x2+x1=x3+x4+x5 → Forbidden P

theorem excludes {P : Nat → Prop} (good : B3 P) : ¬Forbidden P := by
  intro ob
  cases ob with
  | plus1_minus3_plus2 x1 x2 x3 px1 px2 px3 h12 h23 eq =>
    exact SevenPairObstructions.collide good x3 x3 x1 x2 x2 x2
      px3 px3 px1 px2 px2 px2
      (Nat.ne_of_gt (h23)) (Nat.ne_of_gt (h23)) (Nat.ne_of_gt (h23)) (by omega)
  | plus1_minus2_plus1 x1 x2 x3 px1 px2 px3 h12 h23 eq =>
    exact SevenPairObstructions.collide good x3 x1 x1 x2 x2 x1
      px3 px1 px1 px2 px2 px1
      (Nat.ne_of_gt (h23)) (Nat.ne_of_gt (h23)) (Nat.ne_of_gt ((h12).trans h23)) (by omega)
  | plus2_minus3_plus1 x1 x2 x3 px1 px2 px3 h12 h23 eq =>
    exact SevenPairObstructions.collide good x3 x1 x1 x2 x2 x2
      px3 px1 px1 px2 px2 px2
      (Nat.ne_of_gt (h23)) (Nat.ne_of_gt (h23)) (Nat.ne_of_gt (h23)) (by omega)
  | minus1_plus2_minus2_plus1 x1 x2 x3 x4 px1 px2 px3 px4 h12 h23 h34 eq =>
    exact SevenPairObstructions.collide good x4 x2 x2 x1 x3 x3
      px4 px2 px2 px1 px3 px3
      (Nat.ne_of_gt (((h12).trans h23).trans h34)) (Nat.ne_of_gt (h34)) (Nat.ne_of_gt (h34)) (by omega)
  | plus1_minus3_plus1_plus1 x1 x2 x3 x4 px1 px2 px3 px4 h12 h23 h34 eq =>
    exact SevenPairObstructions.collide good x4 x3 x1 x2 x2 x2
      px4 px3 px1 px2 px2 px2
      (Nat.ne_of_gt ((h23).trans h34)) (Nat.ne_of_gt ((h23).trans h34)) (Nat.ne_of_gt ((h23).trans h34)) (by omega)
  | plus1_minus2_minus1_plus2 x1 x2 x3 x4 px1 px2 px3 px4 h12 h23 h34 eq =>
    exact SevenPairObstructions.collide good x4 x4 x1 x2 x2 x3
      px4 px4 px1 px2 px2 px3
      (Nat.ne_of_gt ((h23).trans h34)) (Nat.ne_of_gt ((h23).trans h34)) (Nat.ne_of_gt (h34)) (by omega)
  | plus1_minus1_minus2_plus2 x1 x2 x3 x4 px1 px2 px3 px4 h12 h23 h34 eq =>
    exact SevenPairObstructions.collide good x4 x4 x1 x2 x3 x3
      px4 px4 px1 px2 px3 px3
      (Nat.ne_of_gt ((h23).trans h34)) (Nat.ne_of_gt (h34)) (Nat.ne_of_gt (h34)) (by omega)
  | plus1_minus1_minus1_plus1 x1 x2 x3 x4 px1 px2 px3 px4 h12 h23 h34 eq =>
    exact SevenPairObstructions.collide good x4 x1 x1 x2 x3 x1
      px4 px1 px1 px2 px3 px1
      (Nat.ne_of_gt ((h23).trans h34)) (Nat.ne_of_gt (h34)) (Nat.ne_of_gt (((h12).trans h23).trans h34)) (by omega)
  | plus1_plus1_minus3_plus1 x1 x2 x3 x4 px1 px2 px3 px4 h12 h23 h34 eq =>
    exact SevenPairObstructions.collide good x4 x2 x1 x3 x3 x3
      px4 px2 px1 px3 px3 px3
      (Nat.ne_of_gt (h34)) (Nat.ne_of_gt (h34)) (Nat.ne_of_gt (h34)) (by omega)
  | plus2_minus2_minus1_plus1 x1 x2 x3 x4 px1 px2 px3 px4 h12 h23 h34 eq =>
    exact SevenPairObstructions.collide good x4 x1 x1 x2 x2 x3
      px4 px1 px1 px2 px2 px3
      (Nat.ne_of_gt ((h23).trans h34)) (Nat.ne_of_gt ((h23).trans h34)) (Nat.ne_of_gt (h34)) (by omega)
  | plus2_minus1_minus2_plus1 x1 x2 x3 x4 px1 px2 px3 px4 h12 h23 h34 eq =>
    exact SevenPairObstructions.collide good x4 x1 x1 x2 x3 x3
      px4 px1 px1 px2 px3 px3
      (Nat.ne_of_gt ((h23).trans h34)) (Nat.ne_of_gt (h34)) (Nat.ne_of_gt (h34)) (by omega)
  | minus1_plus1_plus1_minus2_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5 h12 h23 h34 h45 eq =>
    exact SevenPairObstructions.collide good x5 x3 x2 x1 x4 x4
      px5 px3 px2 px1 px4 px4
      (Nat.ne_of_gt ((((h12).trans h23).trans h34).trans h45)) (Nat.ne_of_gt (h45)) (Nat.ne_of_gt (h45)) (by omega)
  | minus1_plus2_minus1_minus1_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5 h12 h23 h34 h45 eq =>
    exact SevenPairObstructions.collide good x5 x2 x2 x1 x3 x4
      px5 px2 px2 px1 px3 px4
      (Nat.ne_of_gt ((((h12).trans h23).trans h34).trans h45)) (Nat.ne_of_gt ((h34).trans h45)) (Nat.ne_of_gt (h45)) (by omega)
  | plus1_minus2_minus1_plus1_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5 h12 h23 h34 h45 eq =>
    exact SevenPairObstructions.collide good x5 x4 x1 x2 x2 x3
      px5 px4 px1 px2 px2 px3
      (Nat.ne_of_gt (((h23).trans h34).trans h45)) (Nat.ne_of_gt (((h23).trans h34).trans h45)) (Nat.ne_of_gt ((h34).trans h45)) (by omega)
  | plus1_minus2_plus1_minus1_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5 h12 h23 h34 h45 eq =>
    exact SevenPairObstructions.collide good x5 x3 x1 x2 x2 x4
      px5 px3 px1 px2 px2 px4
      (Nat.ne_of_gt (((h23).trans h34).trans h45)) (Nat.ne_of_gt (((h23).trans h34).trans h45)) (Nat.ne_of_gt (h45)) (by omega)
  | plus1_minus1_minus2_plus1_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5 h12 h23 h34 h45 eq =>
    exact SevenPairObstructions.collide good x5 x4 x1 x2 x3 x3
      px5 px4 px1 px2 px3 px3
      (Nat.ne_of_gt (((h23).trans h34).trans h45)) (Nat.ne_of_gt ((h34).trans h45)) (Nat.ne_of_gt ((h34).trans h45)) (by omega)
  | plus1_minus1_minus1_minus1_plus2 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5 h12 h23 h34 h45 eq =>
    exact SevenPairObstructions.collide good x5 x5 x1 x2 x3 x4
      px5 px5 px1 px2 px3 px4
      (Nat.ne_of_gt (((h23).trans h34).trans h45)) (Nat.ne_of_gt ((h34).trans h45)) (Nat.ne_of_gt (h45)) (by omega)
  | plus1_minus1_plus1_minus2_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5 h12 h23 h34 h45 eq =>
    exact SevenPairObstructions.collide good x5 x3 x1 x2 x4 x4
      px5 px3 px1 px2 px4 px4
      (Nat.ne_of_gt (((h23).trans h34).trans h45)) (Nat.ne_of_gt (h45)) (Nat.ne_of_gt (h45)) (by omega)
  | plus1_plus1_minus2_minus1_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5 h12 h23 h34 h45 eq =>
    exact SevenPairObstructions.collide good x5 x2 x1 x3 x3 x4
      px5 px2 px1 px3 px3 px4
      (Nat.ne_of_gt ((h34).trans h45)) (Nat.ne_of_gt ((h34).trans h45)) (Nat.ne_of_gt (h45)) (by omega)
  | plus1_plus1_minus1_minus2_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5 h12 h23 h34 h45 eq =>
    exact SevenPairObstructions.collide good x5 x2 x1 x3 x4 x4
      px5 px2 px1 px3 px4 px4
      (Nat.ne_of_gt ((h34).trans h45)) (Nat.ne_of_gt (h45)) (Nat.ne_of_gt (h45)) (by omega)
  | plus2_minus1_minus1_minus1_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5 h12 h23 h34 h45 eq =>
    exact SevenPairObstructions.collide good x5 x1 x1 x2 x3 x4
      px5 px1 px1 px2 px3 px4
      (Nat.ne_of_gt (((h23).trans h34).trans h45)) (Nat.ne_of_gt ((h34).trans h45)) (Nat.ne_of_gt (h45)) (by omega)
  | minus1_plus1_plus1_minus1_minus1_plus1 x1 x2 x3 x4 x5 x6 px1 px2 px3 px4 px5 px6 h12 h23 h34 h45 h56 eq =>
    exact SevenPairObstructions.collide good x6 x3 x2 x1 x4 x5
      px6 px3 px2 px1 px4 px5
      (Nat.ne_of_gt (((((h12).trans h23).trans h34).trans h45).trans h56)) (Nat.ne_of_gt ((h45).trans h56)) (Nat.ne_of_gt (h56)) (by omega)
  | plus1_minus1_minus1_minus1_plus1_plus1 x1 x2 x3 x4 x5 x6 px1 px2 px3 px4 px5 px6 h12 h23 h34 h45 h56 eq =>
    exact SevenPairObstructions.collide good x6 x5 x1 x2 x3 x4
      px6 px5 px1 px2 px3 px4
      (Nat.ne_of_gt ((((h23).trans h34).trans h45).trans h56)) (Nat.ne_of_gt (((h34).trans h45).trans h56)) (Nat.ne_of_gt ((h45).trans h56)) (by omega)
  | plus1_minus1_minus1_plus1_minus1_plus1 x1 x2 x3 x4 x5 x6 px1 px2 px3 px4 px5 px6 h12 h23 h34 h45 h56 eq =>
    exact SevenPairObstructions.collide good x6 x4 x1 x2 x3 x5
      px6 px4 px1 px2 px3 px5
      (Nat.ne_of_gt ((((h23).trans h34).trans h45).trans h56)) (Nat.ne_of_gt (((h34).trans h45).trans h56)) (Nat.ne_of_gt (h56)) (by omega)
  | plus1_minus1_plus1_minus1_minus1_plus1 x1 x2 x3 x4 x5 x6 px1 px2 px3 px4 px5 px6 h12 h23 h34 h45 h56 eq =>
    exact SevenPairObstructions.collide good x6 x3 x1 x2 x4 x5
      px6 px3 px1 px2 px4 px5
      (Nat.ne_of_gt ((((h23).trans h34).trans h45).trans h56)) (Nat.ne_of_gt ((h45).trans h56)) (Nat.ne_of_gt (h56)) (by omega)
  | plus1_plus1_minus1_minus1_minus1_plus1 x1 x2 x3 x4 x5 x6 px1 px2 px3 px4 px5 px6 h12 h23 h34 h45 h56 eq =>
    exact SevenPairObstructions.collide good x6 x2 x1 x3 x4 x5
      px6 px2 px1 px3 px4 px5
      (Nat.ne_of_gt (((h34).trans h45).trans h56)) (Nat.ne_of_gt ((h45).trans h56)) (Nat.ne_of_gt (h56)) (by omega)

end Erdos41.AbsoluteB3Obstructions
#print axioms Erdos41.AbsoluteB3Obstructions.excludes
