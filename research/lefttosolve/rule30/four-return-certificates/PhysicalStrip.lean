prelude
import IdleBlock
import ControlCharacter

namespace Rule30PhysicalStrip

open Rule30Character (Row Signal trajectory)
open Rule30Idle (Bits step)
local infixl:65 " ⊻ " => Bool.xor

/-- Physical coordinates grow eastward from the two driven western cells. -/
def rowPrefix : (w : Nat) → Row → Bits w
  | 0,_ => ()
  | w+1,a => (rowPrefix w a,a w)

theorem prefix_eq_iff : ∀ (w : Nat) (a b : Row),
    rowPrefix w a = rowPrefix w b ↔ ∀ i, i < w → a i = b i
  | 0,_,_ => ⟨fun _ i hi => by omega, fun _ => rfl⟩
  | w+1,a,b => by
    constructor
    · intro h i hi
      have hl := (prefix_eq_iff w a b).mp (congrArg Prod.fst h)
      have he : a w = b w := congrArg Prod.snd h
      by_cases eq : i=w
      · subst i; exact he
      · exact hl i (by omega)
    · intro h
      change (rowPrefix w a,a w) = (rowPrefix w b,b w)
      rw [(prefix_eq_iff w a b).mpr (fun i hi => h i (by omega)),h w (by omega)]

private theorem pair_eq {a b : Type} (x y : a × b) (h : x.1=y.1) (k : x.2=y.2) : x=y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change a=c at h
  change b=d at k
  cases h
  cases k
  rfl

theorem step_prefix (p q : Signal) (a : Row) (n : Nat) :
    ∀ w, step (p n) (q n) w (rowPrefix w (trajectory p q a n)) =
       rowPrefix w (trajectory p q a (n+1))
  | 0 => rfl
  | w+1 => by
    apply pair_eq
    · exact step_prefix p q a n w
    · cases w with
      | zero => rfl
      | succ w => cases w <;> rfl

def evolve (p q : Signal) (w : Nat) (x : Bits w) : Nat → Bits w
  | 0 => x
  | n+1 => step (p n) (q n) w (evolve p q w x n)

theorem evolve_prefix (p q : Signal) (w : Nat) (a : Row) : ∀ n,
    evolve p q w (rowPrefix w a) n = rowPrefix w (trajectory p q a n)
  | 0 => rfl
  | n+1 => by
    change step (p n) (q n) w (evolve p q w (rowPrefix w a) n) = _
    rw [evolve_prefix,step_prefix]

theorem observations_equal_iff (p q r s : Signal) (w t u : Nat) (a b : Row) :
    evolve p q w (rowPrefix w a) t = evolve r s w (rowPrefix w b) u ↔
      ∀ i, i<w → trajectory p q a t i = trajectory r s b u i := by
  rw [evolve_prefix,evolve_prefix,prefix_eq_iff]

#print axioms prefix_eq_iff
#print axioms step_prefix
#print axioms evolve_prefix
#print axioms observations_equal_iff

end Rule30PhysicalStrip
