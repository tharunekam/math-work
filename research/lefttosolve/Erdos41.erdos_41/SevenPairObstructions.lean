module
prelude
public import Init
public import PrefixTransplant

@[expose] public section
namespace Erdos41.SevenPairObstructions
open PrefixTransplant

/-- Each constructor is one of the seven signed displacement lookups,
written with additive natural equalities to avoid truncated subtraction. -/
inductive Obstruction (A : Nat → Prop) (x y : Nat) : Prop where
  | together (a b c d : Nat) : A a → A b → A c → A d →
      x+y+a=b+c+d → Obstruction A x y
  | unit (a b c d : Nat) : A a → A b → A c → A d →
      x+a+b=y+c+d → Obstruction A x y
  | twoOne (a b c : Nat) : A a → A b → A c →
      x+x+c=y+a+b → Obstruction A x y
  | threeOne (a b : Nat) : A a → A b →
      x+x+x=y+a+b → Obstruction A x y
  | oneTwo (a b c : Nat) : A a → A b → A c →
      x+a+b=y+y+c → Obstruction A x y
  | twoTwo (a b : Nat) : A a → A b →
      x+x+a=y+y+b → Obstruction A x y
  | threeTwo (a : Nat) : A a →
      x+x+x=y+y+a → Obstruction A x y

private theorem list_support {Q : Nat → Prop} {a b c : Nat} (ha : Q a) (hb : Q b) (hc : Q c) :
    Supported Q [a,b,c] := by
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl <;> assumption

private theorem collide {Q : Nat → Prop} (B : B3 Q) (a b c d e f : Nat)
    (ha : Q a) (hb : Q b) (hc : Q c) (hd : Q d) (he : Q e) (hf : Q f)
    (ad : a≠d) (ae : a≠e) (af : a≠f) (eq : a+b+c=d+e+f) : False := by
  have p := B [a,b,c] [d,e,f] (list_support ha hb hc) (list_support hd he hf) rfl rfl (by
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero]
    omega)
  have mem := p.mem_iff.mp (show a∈[a,b,c] by simp)
  simpa [ad,ae,af] using mem

/-- A certified pair obstruction excludes the simultaneous selection of the
two candidates in every B3 extension. Only x needs to be fresh here. -/
theorem excludes {A Q : Nat → Prop} {x y : Nat} (B : B3 Q) (old : ∀a,A a → Q a)
    (fresh : ∀a,A a → x≠a) (different : x≠y) (qx : Q x) (qy : Q y) :
    Obstruction A x y → False := by
  intro ob
  cases ob with
  | together a b c d ha hb hc hd eq =>
    exact collide B x y a b c d qx qy (old _ ha) (old _ hb) (old _ hc) (old _ hd)
      (fresh _ hb) (fresh _ hc) (fresh _ hd) eq
  | unit a b c d ha hb hc hd eq =>
    exact collide B x a b y c d qx (old _ ha) (old _ hb) qy (old _ hc) (old _ hd)
      different (fresh _ hc) (fresh _ hd) eq
  | twoOne a b c ha hb hc eq =>
    exact collide B x x c y a b qx qx (old _ hc) qy (old _ ha) (old _ hb)
      different (fresh _ ha) (fresh _ hb) eq
  | threeOne a b ha hb eq =>
    exact collide B x x x y a b qx qx qx qy (old _ ha) (old _ hb)
      different (fresh _ ha) (fresh _ hb) eq
  | oneTwo a b c ha hb hc eq =>
    exact collide B x a b y y c qx (old _ ha) (old _ hb) qy qy (old _ hc)
      different different (fresh _ hc) eq
  | twoTwo a b ha hb eq =>
    exact collide B x x a y y b qx qx (old _ ha) qy qy (old _ hb)
      different different (fresh _ hb) eq
  | threeTwo a ha eq =>
    exact collide B x x x y y a qx qx qx qy qy (old _ ha)
      different different (fresh _ ha) eq

end Erdos41.SevenPairObstructions
#print axioms Erdos41.SevenPairObstructions.excludes
