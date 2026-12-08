prelude
import ControlMonomials
import Init.Omega

namespace Rule30Control

local infixl:65 " ⊻ " => Bool.xor

abbrev Input := Nat → Bool
abbrev Observation := Input → Bool

def tail (a : Input) : Input := fun i => a (i+1)

def prepend (b : Bool) (a : Input) : Input
  | 0 => b
  | i+1 => a i

/-- A monomial evaluated on successive input bits, most significant first. -/
def value : Support → Observation
  | [] => fun _ => true
  | b::s => fun a => ((!b) || a 0) && value s (tail a)

def lowerShear : Nat → Support → Input → Input
  | 0, s, a => prepend (a 0 ⊻ value s (tail a)) (tail a)
  | i+1, s, a => prepend (a 0) (lowerShear i s (tail a))

private theorem factor_product (b c x y z : Bool) :
    (((! (b || c)) || x) && (y && z)) =
      ((((!b) || x) && y) && (((!c) || x) && z)) := by
  cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl

private theorem shear_product (a b c : Bool) :
    (((a ⊻ b) && c) ⊻ (a && c)) = (c && b) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem factored_xor (b x y : Bool) :
    ((b && x) ⊻ (b && y)) = (b && (x ⊻ y)) := by
  cases b <;> cases x <;> cases y <;> rfl

theorem join_length : ∀ s t : Support, (join s t).length = s.length
  | [], [] => rfl
  | [], _::_ => rfl
  | _::_, [] => rfl
  | b::s, c::t => by
    change (join s t).length + 1 = s.length + 1
    rw [join_length s t]

theorem join_value : ∀ s t : Support, s.length = t.length →
    ∀ a, value (join s t) a = (value s a && value t a)
  | [], [], _, _ => rfl
  | [], _::_, h, _ => by simp at h
  | _::_, [], h, _ => by simp at h
  | b::s, c::t, h, a => by
    change (((! (b || c)) || a 0) && value (join s t) (tail a)) = _
    rw [join_value s t (by simp only [List.length_cons] at h; omega)]
    exact factor_product _ _ _ _ _

theorem change_length : ∀ s t : Support, changes s t → s.length = t.length
  | [], [], h => False.elim h
  | [], _::_, h => False.elim h
  | _::_, [], h => False.elim h
  | b::s, c::t, h => by
    rcases h with ⟨_, _, u, _, _, eq⟩ | ⟨_, hc⟩
    · have len := congrArg List.length eq
      rw [join_length] at len
      exact congrArg Nat.succ len
    · exact congrArg Nat.succ (change_length s t hc)

/-- Every combinatorial change is the actual Boolean finite difference
created by a legal lower shear, fitting the represented width exactly. -/
theorem realizes_change : ∀ m u : Support, changes m u →
    ∃ i s, i+1+s.length = m.length ∧ legal s ∧
      ∀ a, (value m (lowerShear i s a) ⊻ value m a) = value u a
  | [], [], h => False.elim h
  | [], _::_, h => False.elim h
  | _::_, [], h => False.elim h
  | b::m, c::u, h => by
    rcases h with ⟨hb,hc,s,hlen,hlegal,eq⟩ | ⟨eq,h'⟩
    · subst b
      subst c
      subst u
      refine ⟨0,s,by simp only [List.length_cons]; omega,hlegal,?_⟩
      intro a
      change (((a 0 ⊻ value s (tail a)) && value m (tail a)) ⊻
        (a 0 && value m (tail a))) = value (join m s) (tail a)
      rw [join_value m s hlen.symm]
      exact shear_product _ _ _
    · subst c
      obtain ⟨i,s,len,hs,w⟩ := realizes_change m u h'
      refine ⟨i+1,s,by simp only [List.length_cons]; omega,hs,?_⟩
      intro a
      change ((((!b) || a 0) && value m (lowerShear i s (tail a))) ⊻
          (((!b) || a 0) && value m (tail a))) =
        (((!b) || a 0) && value u (tail a))
      rw [factored_xor,w]

/-- Any additive functional invariant under the permissible physical lower
substitutions vanishes on every legal nonalternating basis monomial. -/
theorem invariant_vanishes (w : Nat) (f : Observation → Bool)
    (linear : ∀ g h, f (fun a => g a ⊻ h a) = (f g ⊻ f h))
    (invariant : ∀ (m : Support) (i : Nat) (s : Support),
      m.length = w → legal m → i+1+s.length = w → legal s →
        f (fun a => value m (lowerShear i s a)) = f (value m))
    (u : Support) (hw : u.length = w) (hu : legal u)
    (hne : u ≠ alternating true u.length) : f (value u) = false := by
  obtain ⟨m,hm,hc⟩ := all_others_changed u hu hne
  have hmw := (change_length m u hc).trans hw
  obtain ⟨i,s,hs,hl,e⟩ := realizes_change m u hc
  have obs : (fun a => value m (lowerShear i s a) ⊻ value m a) = value u := funext e
  rw [← obs,linear,invariant m i s hmw hm (hs.trans hmw) hl]
  cases f (value m) <;> rfl

#print axioms join_value
#print axioms realizes_change
#print axioms invariant_vanishes

end Rule30Control
