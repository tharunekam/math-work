module

public import CubicCycleBoundary

@[expose] public section

namespace Erdos552.HostCubic

variable {V : Type}

def degreeThree (E : V → V → Prop) (v : V) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ x, E v x ↔ x = a ∨ x = b ∨ x = c

def wholeLeave (E : V → V → Prop) (core : Fin 4 → V) : Prop :=
  ∀ i v, core i ≠ v → ((¬ ∃ w, E (core i) w ∧ E v w) ↔
    ∃ j : Fin 4, v = core j ∧ i.val % 2 ≠ j.val % 2)

def Injective {A B : Type} (f : A → B) : Prop := ∀ ⦃i j⦄, f i = f j → i = j

def SquareFree (E : V → V → Prop) : Prop :=
  ∀ a b x y, a ≠ b → E a x → E b x → E a y → E b y → x = y

end Erdos552.HostCubic
