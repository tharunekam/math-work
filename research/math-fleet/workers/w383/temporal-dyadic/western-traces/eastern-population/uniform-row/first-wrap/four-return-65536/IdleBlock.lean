prelude
import Init.Omega

namespace Rule30Idle

local infixl:65 " ⊻ " => Bool.xor

def Bits : Nat → Type
  | 0 => Unit
  | n+1 => Bits n × Bool

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => f (iter f n x)

theorem iter_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iter f (m+n) x = iter f n (iter f m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

def extend {α : Type} (f : α → α) (g : α → Bool) (z : α × Bool) : α × Bool :=
  (f z.1,z.2 ⊻ g z.1)

def cumulative {α : Type} (f : α → α) (g : α → Bool) : Nat → α → Bool
  | 0, _ => false
  | n+1, x => cumulative f g n x ⊻ g (iter f n x)

private theorem assoc (a b c : Bool) : ((a ⊻ b) ⊻ c) = (a ⊻ (b ⊻ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem twice (a b : Bool) : (a ⊻ b) ⊻ b = a := by
  cases a <;> cases b <;> rfl

theorem iter_extend {α : Type} (f : α → α) (g : α → Bool) (n : Nat) (x : α) (b : Bool) :
    iter (extend f g) n (x,b) = (iter f n x,b ⊻ cumulative f g n x) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    change extend f g (iter (extend f g) n (x,b)) = _
    rw [ih]
    exact congrArg (fun v => (f (iter f n x),v)) (assoc _ _ _)

theorem lift_period {α : Type} (f : α → α) (g : α → Bool) (n : Nat)
    (h : ∀ a, iter f n a = a) (z : α × Bool) :
    iter (extend f g) (n+n) z = z := by
  obtain ⟨x,b⟩ := z
  rw [iter_add,iter_extend,h,iter_extend,h,twice]

def triangular : (w : Nat) → (Bits w → Bits w) → Prop
  | 0, _ => True
  | w+1, f => ∃ (a : Bits w → Bits w) (b : Bits w → Bool),
      triangular w a ∧ f = extend a b

theorem triangular_period : ∀ (w : Nat) (f : Bits w → Bits w),
    triangular w f → ∀ x, iter f (2^w) x = x
  | 0, _, _, x => by exact @Subsingleton.elim Unit inferInstance _ _
  | w+1, f, h, x => by
    obtain ⟨a,b,ha,hf⟩ := h
    subst f
    rw [Nat.pow_succ, Nat.mul_two]
    exact lift_period a b (2^w) (triangular_period w a ha) x

def neighbors (p q : Bool) : (w : Nat) → Bits w → Bool × Bool
  | 0, _ => (p,q)
  | w+1, z => ((neighbors p q w z.1).2,z.2)

def step (p q : Bool) : (w : Nat) → Bits w → Bits w
  | 0, _ => ()
  | w+1, z =>
    (step p q w z.1, z.2 ⊻ ((neighbors p q w z.1).1 || (neighbors p q w z.1).2))

private theorem rule_triangular (p q : Bool) : ∀ w, triangular w (step p q w)
  | 0 => True.intro
  | w+1 => ⟨step p q w,fun z => (neighbors p q w z).1 || (neighbors p q w z).2,
      rule_triangular p q w,rfl⟩

theorem constant_control_period (p q : Bool) (w : Nat) (x : Bits w) :
    iter (step p q w) (2^w) x = x :=
  triangular_period w (step p q w) (rule_triangular p q w) x

theorem width_one (p q a : Bool) :
    (step p q 1 ((),a)).2 = (a ⊻ (p || q)) := rfl

theorem width_two (p q a b : Bool) :
    step p q 2 (((),a),b) = (((),a ⊻ (p || q)),b ⊻ (q || a)) := rfl

#print axioms iter_extend
#print axioms lift_period
#print axioms triangular_period
#print axioms constant_control_period
#print axioms width_one
#print axioms width_two

end Rule30Idle
