import Init

namespace Rule30ANF

local infixl:65 " ⊻ " => Bool.xor

/-- Tuples and coefficient trees place the highest-index variable first. -/
def Point : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Point n

def Poly : Nat → Type
  | 0 => Bool
  | n+1 => Poly n × Poly n

def eval : (n : Nat) → Poly n → Point n → Bool
  | 0, f, _ => f
  | n+1, f, x => eval n f.1 x.2 ⊻ (x.1 && eval n f.2 x.2)

def expand : (n : Nat) → (Point n → Bool) → Poly n
  | 0, f => f ()
  | n+1, f => (expand n (fun x => f (false,x)),
                expand n (fun x => f (false,x) ⊻ f (true,x)))

private theorem decompose (a b t : Bool) :
    a ⊻ (t && (a ⊻ b)) = (if t then b else a) := by
  cases a <;> cases b <;> cases t <;> rfl

private theorem toggle (a b : Bool) : (a ⊻ (false && b)) ⊻ (a ⊻ (true && b)) = b := by
  cases a <;> cases b <;> rfl

theorem eval_expand : ∀ (n : Nat) (f : Point n → Bool) (x : Point n),
    eval n (expand n f) x = f x
  | 0, _, () => rfl
  | n+1, f, (t,x) => by
    change eval n (expand n _) x ⊻ (t && eval n (expand n _) x) = _
    rw [eval_expand n,eval_expand n,decompose]
    cases t <;> rfl

theorem expand_eval : ∀ (n : Nat) (f : Poly n), expand n (eval n f) = f
  | 0, _ => rfl
  | n+1, (a,b) => by
    change (expand n (fun x => eval n a x ⊻ (false && eval n b x)),
      expand n (fun x => (eval n a x ⊻ (false && eval n b x)) ⊻
        (eval n a x ⊻ (true && eval n b x)))) = (a,b)
    have l : (fun x => eval n a x ⊻ (false && eval n b x)) = eval n a := by
      funext x; cases eval n a x <;> rfl
    have r : (fun x => (eval n a x ⊻ (false && eval n b x)) ⊻
        (eval n a x ⊻ (true && eval n b x))) = eval n b := by
      funext x; exact toggle _ _
    rw [l,r,expand_eval n,expand_eval n]

theorem observational_uniqueness (n : Nat) (a b : Poly n)
    (agree : ∀ x, eval n a x = eval n b x) : a = b :=
  (expand_eval n a).symm.trans ((congrArg (expand n) (funext agree)).trans (expand_eval n b))

def add : (n : Nat) → Poly n → Poly n → Poly n
  | 0, a, b => a ⊻ b
  | n+1, a, b => (add n a.1 b.1,add n a.2 b.2)

private theorem lin (a b c d t : Bool) :
    (a ⊻ b) ⊻ (t && (c ⊻ d)) = (a ⊻ (t && c)) ⊻ (b ⊻ (t && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases t <;> rfl

theorem eval_add : ∀ (n : Nat) (f g : Poly n) (x : Point n),
    eval n (add n f g) x = eval n f x ⊻ eval n g x
  | 0, _, _, _ => rfl
  | n+1, (a,b), (c,d), (t,x) => by
    change eval n (add n a c) x ⊻ (t && eval n (add n b d) x) = _
    rw [eval_add n,eval_add n]
    exact lin _ _ _ _ _

#print axioms eval_expand
#print axioms expand_eval
#print axioms observational_uniqueness
#print axioms eval_add

end Rule30ANF
