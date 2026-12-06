prelude
import Init.Data.Bool
import Init.Data.Nat.Div.Basic

namespace Rule30PairFlux

abbrev Word := Nat → Bool

def add (x y : Word) : Word := fun s => x s ^^ y s
def diff (x : Word) : Word := fun s => x ((s+1)%16) ^^ x (s%16)
def pair (x y : Word) : Word := fun s => x s && y s

def total (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => total f n ^^ f n

def boundary (M : Nat → Word → Nat → Bool) (h j : Nat) (A : Nat → Word) (t : Nat) :=
  M (h+j) (A j) t ^^ (M (h+j) (A (j+1)) t ^^ M (h+(j+1)) (A (j+1)) t)

private theorem cancel (x y z w v : Bool) :
    ((x ^^ (y ^^ z)) ^^ ((w ^^ v) ^^ (x ^^ y)))=(z ^^ (w ^^ v)) := by
  cases x <;> cases y <;> cases z <;> cases w <;> cases v <;> rfl

/-- The offset changes by one when the next diagonal is peeled. -/
theorem step (M : Nat → Word → Nat → Bool)
    (lin : ∀ a f g t, M a (add f g) t=(M a f t ^^ M a g t))
    (adj : ∀ a f t, M a (diff f) t=(M (a+1) f t ^^ M (a+2) f t))
    (A B : Nat → Word) (law : ∀ j, B j=add (diff (A (j+2))) (add (A j) (A (j+1))))
    (h j t : Nat) :
    (boundary M h j A t ^^ M (h+j) (B j) t)=boundary M h (j+1) A t := by
  rw [law,lin,lin,adj]
  unfold boundary
  exact cancel _ _ _ _ _

/-- The sum over all removed pairs depends only on the two endpoint cells at each end. -/
theorem strip (M : Nat → Word → Nat → Bool)
    (lin : ∀ a f g t, M a (add f g) t=(M a f t ^^ M a g t))
    (adj : ∀ a f t, M a (diff f) t=(M (a+1) f t ^^ M (a+2) f t))
    (A B : Nat → Word) (law : ∀ j, B j=add (diff (A (j+2))) (add (A j) (A (j+1))))
    (h w t : Nat) :
    total (fun j => M (h+j) (B j) t) w=(boundary M h 0 A t ^^ boundary M h w A t) := by
  induction w with
  | zero => simp [total]
  | succ w ih =>
    rw [total,ih,Bool.xor_assoc,step M lin adj A B law]

private theorem right_bit (a b c : Bool) :
    (a && b)=(((c ^^ (a || b)) ^^ c) ^^ (a ^^ b)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem left_bit (a b c : Bool) :
    (b && c)=(((a ^^ (b || c)) ^^ c) ^^ (a ^^ b)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The right moving-coordinate Rule 30 update supplies precisely the telescope source. -/
theorem right_strip (M : Nat → Word → Nat → Bool)
    (lin : ∀ a f g t, M a (add f g) t=(M a f t ^^ M a g t))
    (adj : ∀ a f t, M a (diff f) t=(M (a+1) f t ^^ M (a+2) f t))
    (A : Nat → Word) (phase : ∀ j s, A j (s%16)=A j s)
    (evol : ∀ j s, A (j+2) ((s+1)%16)=(A (j+2) s ^^ (A j s || A (j+1) s)))
    (w t : Nat) :
    total (fun j => M (2+j) (pair (A j) (A (j+1))) t) w=
      (boundary M 2 0 A t ^^ boundary M 2 w A t) := by
  apply strip M lin adj
  intro j
  funext s
  simp only [pair,add,diff,evol,phase]
  exact right_bit _ _ _

/-- On the left, A j is the column of physical offset j-1 (A 0 is the exterior). -/
theorem left_strip (M : Nat → Word → Nat → Bool)
    (lin : ∀ a f g t, M a (add f g) t=(M a f t ^^ M a g t))
    (adj : ∀ a f t, M a (diff f) t=(M (a+1) f t ^^ M (a+2) f t))
    (A : Nat → Word) (phase : ∀ j s, A j (s%16)=A j s)
    (evol : ∀ j s, A (j+2) ((s+1)%16)=(A j s ^^ (A (j+1) s || A (j+2) s)))
    (w t : Nat) :
    total (fun j => M (1+j) (pair (A (j+1)) (A (j+2))) t) w=
      (boundary M 1 0 A t ^^ boundary M 1 w A t) := by
  apply strip M lin adj
  intro j
  funext s
  simp only [pair,add,diff,evol,phase]
  exact left_bit _ _ _

end Rule30PairFlux
#print axioms Rule30PairFlux.step
#print axioms Rule30PairFlux.strip
#print axioms Rule30PairFlux.right_strip
#print axioms Rule30PairFlux.left_strip

