prelude
import Init.Data.Fin.Lemmas

namespace W102.SignedHoleQuartic
abbrev F := Fin 3
inductive Digit where | z | p | m
def repr : Digit → F | .z => 0 | .p => 1 | .m => 2
def fromFin : Fin 3 → Digit := Fin.cases .z (Fin.cases .p (Fin.cases .m Fin.elim0))
theorem repr_fromFin : ∀ v : Fin 3, repr (fromFin v)=v :=
  Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))

def dneg : Digit → Digit | .z => .z | .p => .m | .m => .p
def dmul (a : Digit) : Digit → Digit | .z => .z | .p => a | .m => dneg a
def dadd : Digit → Digit → Digit
  | .z,b => b
  | a,.z => a
  | .p,.p => .m
  | .m,.m => .p
  | .p,.m | .m,.p => .z

theorem addz (a : Digit) : dadd a .z=a := by cases a <;> rfl
theorem zadd (a : Digit) : dadd .z a=a := rfl
theorem reprAdd (a b : Digit) : repr (dadd a b)=repr a+repr b := by cases a <;> cases b <;> rfl
theorem reprMul (a b : Digit) : repr (dmul a b)=repr a*repr b := by cases a <;> cases b <;> rfl

def gate : Digit → Digit → Digit
  | .z,_ => .z
  | _,.z => .p
  | _,_ => .z

theorem gate_square (a b : Digit) :
    repr (gate a b)=(repr a*repr a)*(1+2*(repr b*repr b)) := by cases a <;> cases b <;> rfl

inductive Sector where | short | first | second | third
def sector : Digit → Digit → Digit → Sector
  | _,.z,.p | _,.z,.m => .first
  | .p,_,.z | .m,_,.z => .second
  | .z,.p,_ | .z,.m,_ => .third
  | _,_,_ => .short

def label {α : Type} (zero a b c : α) : Sector → α
  | .short => zero | .first => a | .second => b | .third => c

private theorem digitLabel (a b c u v w : Digit) :
    label .z u v w (sector a b c)=
      dadd (dadd (dmul u (gate c b)) (dmul v (gate a c))) (dmul w (gate b a)) := by
  cases a <;> cases b <;> cases c <;> simp only [sector,label,gate,dmul,addz,zadd]

private theorem labelRepr (a b c : Digit) (s : Sector) :
    repr (label .z a b c s)=label (0 : F) (repr a) (repr b) (repr c) s := by cases s <;> rfl

/-- In the signed hole basis the selector is a reduced quartic in three coordinates. -/
theorem sector_quartic (a b c : Digit) (u v w : F) :
    label (0 : F) u v w (sector a b c)=
      u*((repr c*repr c)*(1+2*(repr b*repr b)))+
      v*((repr a*repr a)*(1+2*(repr c*repr c)))+
      w*((repr b*repr b)*(1+2*(repr a*repr a))) := by
  have h := congrArg repr (digitLabel a b c (fromFin u) (fromFin v) (fromFin w))
  simp only [labelRepr,reprAdd,reprMul,gate_square,repr_fromFin] at h
  exact h

def live : Digit → Bool | .z => false | .p | .m => true
structure HoleOrbits (f : Digit → Digit → Digit → F) (u v w : F) : Prop where
  origin : f .z .z .z=0
  corners : ∀ a b c, live a=true → live b=true → live c=true → f a b c=0
  first : ∀ a c, live c=true → f a .z c=u
  second : ∀ a b, live a=true → f a b .z=v
  third : ∀ b c, live b=true → f .z b c=w

/-- Every scalar signed table with the three classified long orbits has this quartic form. -/
theorem signed_host_quartic (f : Digit → Digit → Digit → F) (u v w : F)
    (h : HoleOrbits f u v w) (a b c : Digit) :
    f a b c=u*((repr c*repr c)*(1+2*(repr b*repr b)))+
      v*((repr a*repr a)*(1+2*(repr c*repr c)))+
      w*((repr b*repr b)*(1+2*(repr a*repr a))) := by
  refine Eq.trans ?_ (sector_quartic a b c u v w)
  cases a <;> cases b <;> cases c <;>
    first | exact h.origin | exact h.first _ _ rfl | exact h.second _ _ rfl |
          exact h.third _ _ rfl | exact h.corners _ _ _ rfl rfl rfl

end W102.SignedHoleQuartic
