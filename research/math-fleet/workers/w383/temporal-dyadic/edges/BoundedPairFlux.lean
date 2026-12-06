prelude
import PairFlux

namespace Rule30PairFlux

theorem total_congr_before (f g : Nat → Bool) (w : Nat) (same : ∀ j, j<w → f j=g j) :
    total f w=total g w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [total,total,ih (fun j hj => same j (Nat.lt_succ_of_lt hj)),same w (Nat.lt_succ_self w)]

theorem bounded_strip (M : Nat → Word → Nat → Bool)
    (lin : ∀ a f g t, M a (add f g) t=(M a f t ^^ M a g t))
    (adj : ∀ a f t, M a (diff f) t=(M (a+1) f t ^^ M (a+2) f t))
    (A B : Nat → Word) (h w t : Nat)
    (law : ∀ j, j<w → B j=add (diff (A (j+2))) (add (A j) (A (j+1)))) :
    total (fun j => M (h+j) (B j) t) w=(boundary M h 0 A t ^^ boundary M h w A t) := by
  let C j := add (diff (A (j+2))) (add (A j) (A (j+1)))
  calc
    _=total (fun j => M (h+j) (C j) t) w :=
      total_congr_before _ _ _ (fun j hj => congrArg (fun f => M (h+j) f t) (law j hj))
    _=_ := strip M lin adj A C (fun _ => rfl) h w t

private theorem left_identity (a b c : Bool) :
    (b && c)=(((a ^^ (b || c)) ^^ c) ^^ (a ^^ b)) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem right_identity (a b c : Bool) :
    (a && b)=(((c ^^ (b || a)) ^^ c) ^^ (a ^^ b)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bounded_left (M : Nat → Word → Nat → Bool)
    (lin : ∀ a f g t, M a (add f g) t=(M a f t ^^ M a g t))
    (adj : ∀ a f t, M a (diff f) t=(M (a+1) f t ^^ M (a+2) f t))
    (A : Nat → Word) (w t : Nat)
    (phase : ∀ j s, A j (s%16)=A j s)
    (evol : ∀ j, j<w → ∀ s, A (j+2) ((s+1)%16)=(A j s ^^ (A (j+1) s || A (j+2) s))) :
    total (fun j => M (1+j) (pair (A (j+1)) (A (j+2))) t) w=
      (boundary M 1 0 A t ^^ boundary M 1 w A t) := by
  apply bounded_strip M lin adj
  intro j hj
  funext s
  simp only [pair,add,diff,evol j hj,phase]
  exact left_identity _ _ _

theorem bounded_right (M : Nat → Word → Nat → Bool)
    (lin : ∀ a f g t, M a (add f g) t=(M a f t ^^ M a g t))
    (adj : ∀ a f t, M a (diff f) t=(M (a+1) f t ^^ M (a+2) f t))
    (A : Nat → Word) (w t : Nat)
    (phase : ∀ j s, A j (s%16)=A j s)
    (evol : ∀ j, j<w → ∀ s, A (j+2) ((s+1)%16)=(A (j+2) s ^^ (A (j+1) s || A j s))) :
    total (fun j => M (2+j) (pair (A j) (A (j+1))) t) w=
      (boundary M 2 0 A t ^^ boundary M 2 w A t) := by
  apply bounded_strip M lin adj
  intro j hj
  funext s
  simp only [pair,add,diff,evol j hj,phase]
  exact right_identity _ _ _

end Rule30PairFlux
#print axioms Rule30PairFlux.bounded_strip
#print axioms Rule30PairFlux.bounded_left
#print axioms Rule30PairFlux.bounded_right
