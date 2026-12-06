module
prelude
public import SevenPairObstructions

@[expose] public section
namespace Erdos41.ThreeSiteObstructions
open PrefixTransplant

/-- Constructor names give the signed coefficients of (x,y,z). Each of the
three new sites has nonzero coefficient, and z has positive coefficient. -/
inductive Obstruction (A : Nat → Prop) (x y z : Nat) : Prop where
  | minus3_plus1_plus1 (a : Nat) : A a → z+y+a=x+x+x → Obstruction A x y z
  | minus2_minus1_plus1 (a b : Nat) : A a → A b → z+a+b=x+x+y → Obstruction A x y z
  | minus2_minus1_plus2 (a : Nat) : A a → z+z+a=x+x+y → Obstruction A x y z
  | minus2_plus1_plus1 (a b : Nat) : A a → A b → z+y+a=x+x+b → Obstruction A x y z
  | minus1_minus2_plus1 (a b : Nat) : A a → A b → z+a+b=x+y+y → Obstruction A x y z
  | minus1_minus2_plus2 (a : Nat) : A a → z+z+a=x+y+y → Obstruction A x y z
  | minus1_minus1_plus1 (a b c : Nat) : A a → A b → A c → z+a+b=x+y+c → Obstruction A x y z
  | minus1_minus1_plus2 (a b : Nat) : A a → A b → z+z+a=x+y+b → Obstruction A x y z
  | minus1_plus1_plus1 (a b c : Nat) : A a → A b → A c → z+y+a=x+b+c → Obstruction A x y z
  | plus1_minus3_plus1 (a : Nat) : A a → z+x+a=y+y+y → Obstruction A x y z
  | plus1_minus3_plus2 : z+z+x=y+y+y → Obstruction A x y z
  | plus1_minus2_plus1 (a b : Nat) : A a → A b → z+x+a=y+y+b → Obstruction A x y z
  | plus1_minus1_plus1 (a b c : Nat) : A a → A b → A c → z+x+a=y+b+c → Obstruction A x y z
  | plus2_minus3_plus1 : z+x+x=y+y+y → Obstruction A x y z
  | plus2_minus2_plus1 (a : Nat) : A a → z+x+x=y+y+a → Obstruction A x y z

theorem excludes {A Q : Nat → Prop} {x y z : Nat} (B : B3 Q) (old : ∀a,A a → Q a)
    (fresh : ∀a,A a → z≠a) (zx : z≠x) (zy : z≠y) (qx : Q x) (qy : Q y) (qz : Q z) :
    Obstruction A x y z → False := by
  intro ob
  cases ob with
  | minus3_plus1_plus1 a ha eq =>
    exact SevenPairObstructions.collide B z y a x x x
      qz qy (old _ ha) qx qx qx zx zx zx eq
  | minus2_minus1_plus1 a b ha hb eq =>
    exact SevenPairObstructions.collide B z a b x x y
      qz (old _ ha) (old _ hb) qx qx qy zx zx zy eq
  | minus2_minus1_plus2 a ha eq =>
    exact SevenPairObstructions.collide B z z a x x y
      qz qz (old _ ha) qx qx qy zx zx zy eq
  | minus2_plus1_plus1 a b ha hb eq =>
    exact SevenPairObstructions.collide B z y a x x b
      qz qy (old _ ha) qx qx (old _ hb) zx zx (fresh _ hb) eq
  | minus1_minus2_plus1 a b ha hb eq =>
    exact SevenPairObstructions.collide B z a b x y y
      qz (old _ ha) (old _ hb) qx qy qy zx zy zy eq
  | minus1_minus2_plus2 a ha eq =>
    exact SevenPairObstructions.collide B z z a x y y
      qz qz (old _ ha) qx qy qy zx zy zy eq
  | minus1_minus1_plus1 a b c ha hb hc eq =>
    exact SevenPairObstructions.collide B z a b x y c
      qz (old _ ha) (old _ hb) qx qy (old _ hc) zx zy (fresh _ hc) eq
  | minus1_minus1_plus2 a b ha hb eq =>
    exact SevenPairObstructions.collide B z z a x y b
      qz qz (old _ ha) qx qy (old _ hb) zx zy (fresh _ hb) eq
  | minus1_plus1_plus1 a b c ha hb hc eq =>
    exact SevenPairObstructions.collide B z y a x b c
      qz qy (old _ ha) qx (old _ hb) (old _ hc) zx (fresh _ hb) (fresh _ hc) eq
  | plus1_minus3_plus1 a ha eq =>
    exact SevenPairObstructions.collide B z x a y y y
      qz qx (old _ ha) qy qy qy zy zy zy eq
  | plus1_minus3_plus2 eq =>
    exact SevenPairObstructions.collide B z z x y y y
      qz qz qx qy qy qy zy zy zy eq
  | plus1_minus2_plus1 a b ha hb eq =>
    exact SevenPairObstructions.collide B z x a y y b
      qz qx (old _ ha) qy qy (old _ hb) zy zy (fresh _ hb) eq
  | plus1_minus1_plus1 a b c ha hb hc eq =>
    exact SevenPairObstructions.collide B z x a y b c
      qz qx (old _ ha) qy (old _ hb) (old _ hc) zy (fresh _ hb) (fresh _ hc) eq
  | plus2_minus3_plus1 eq =>
    exact SevenPairObstructions.collide B z x x y y y
      qz qx qx qy qy qy zy zy zy eq
  | plus2_minus2_plus1 a ha eq =>
    exact SevenPairObstructions.collide B z x x y y a
      qz qx qx qy qy (old _ ha) zy zy (fresh _ ha) eq

end Erdos41.ThreeSiteObstructions
#print axioms Erdos41.ThreeSiteObstructions.excludes
