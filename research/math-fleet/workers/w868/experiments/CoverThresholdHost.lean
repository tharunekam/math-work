module
prelude
public import Init.Data.Fin.Basic
public import Init.NotationExtra

@[expose] public section
namespace W868.CoverThreshold

universe u v

/-- Either orientation of the labelled host edge is allowed. -/
def Joins {V : Type u} (edge : V × V) (x y : V) : Prop := edge = (x,y) ∨ edge = (y,x)

structure Host {X : Type u} (V : Type v) (T : X → X → X → Prop) where
  adj : V → V → Prop
  symm : ∀ x y, adj x y → adj y x
  irr : ∀ x, ¬ adj x x
  noFour : ∀ x y z w, adj x y → adj x z → adj x w → adj y z → adj y w → adj z w → False
  endpoints : X → V × V
  present : ∀ i, adj (endpoints i).1 (endpoints i).2
  realizes : ∀ a b c, T a b c → ∃ x y z, Joins (endpoints a) x y ∧
    Joins (endpoints b) y z ∧ Joins (endpoints c) z x

def Host.Cover {X : Type u} {V : Type v} {T : X → X → X → Prop}
    (H : Host V T) (k : Nat) : Prop :=
  ∃ index : V → Option (Fin k),
    (∀ {x y i}, index x=some i → index y=some i → x=y) ∧
    (∀ x y, index x=none → index y=none → ¬ H.adj x y)

def Folds {X : Type u} (T : X → X → X → Prop) : Prop :=
  ∃ f : X → Fin 3, ∀ a b c, T a b c → f a ≠ f b ∧ f b ≠ f c ∧ f c ≠ f a

end W868.CoverThreshold
