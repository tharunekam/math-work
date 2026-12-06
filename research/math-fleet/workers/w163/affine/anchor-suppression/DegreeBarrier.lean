namespace W163DegreeBarrier

def bx (a b : Bool) : Bool := if a then !b else b

abbrev Vec (n : Nat) := Fin n → Bool

def plus {n : Nat} (x y : Vec n) : Vec n := fun i => bx (x i) (y i)

def shift {n : Nat} (u z : Vec n) (b : Bool) : Vec n :=
  if b then plus u z else u

theorem plus_assoc {n : Nat} (x y z : Vec n) :
    plus x (plus y z) = plus (plus x y) z := by
  funext i
  change bx (x i) (bx (y i) (z i)) = bx (bx (x i) (y i)) (z i)
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem plus_swap_middle {n : Nat} (x y z : Vec n) :
    plus (plus x z) y = plus (plus x y) z := by
  funext i
  change bx (bx (x i) (z i)) (y i) = bx (bx (x i) (y i)) (z i)
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem plus_cancel_shift {n : Nat} (x y z : Vec n) :
    plus (plus x z) (plus y z) = plus x y := by
  funext i
  change bx (bx (x i) (z i)) (bx (y i) (z i)) = bx (x i) (y i)
  cases x i <;> cases y i <;> cases z i <;> rfl

-- Coordinatewise version of the two-coset additive extension.
theorem extend_additive {n : Nat} (H : Vec n → Prop) (f : Vec n → Bool)
    (z : Vec n)
    (closed : ∀ u v, H u → H v → H (plus u v))
    (hadd : ∀ u v, H u → H v → f (plus u v) = bx (f u) (f v))
    (hcross : ∀ u, H u → f (plus u z) = bx (f u) (f z))
    (u v : Vec n) (hu : H u) (hv : H v) (a b : Bool) :
    f (plus (shift u z a) (shift v z b)) =
      bx (f (shift u z a)) (f (shift v z b)) := by
  have huv := closed u v hu hv
  cases a <;> cases b
  · exact hadd u v hu hv
  · change f (plus u (plus v z)) = bx (f u) (f (plus v z))
    rw [plus_assoc, hcross (plus u v) huv, hadd u v hu hv, hcross v hv]
    cases f u <;> cases f v <;> cases f z <;> rfl
  · change f (plus (plus u z) v) = bx (f (plus u z)) (f v)
    rw [plus_swap_middle, hcross (plus u v) huv, hadd u v hu hv, hcross u hu]
    cases f u <;> cases f v <;> cases f z <;> rfl
  · change f (plus (plus u z) (plus v z)) =
      bx (f (plus u z)) (f (plus v z))
    rw [plus_cancel_shift, hadd u v hu hv, hcross u hu, hcross v hv]
    cases f u <;> cases f v <;> cases f z <;> rfl

-- Diagonal-zero scalar identities used for the improved degree costs.
theorem first_eval (a b c : Bool) (ha : a = false) :
    bx (bx a b) c = bx b c := by
  rw [ha]
  rfl

theorem second_eval (a b c e : Bool) (hb : b = false) (hce : c = e) :
    bx (bx a b) c = bx a e := by
  rw [hb, hce]
  cases a <;> rfl

-- A missing Boolean coordinate contributes zero to a paired parity sum.
def pairedSum {α : Type} (f : α → Bool → Bool) : List α → Bool
  | [] => false
  | a :: as => bx (bx (f a false) (f a true)) (pairedSum f as)

theorem pairedSum_zero {α : Type} (f : α → Bool → Bool)
    (h : ∀ a, f a false = f a true) (xs : List α) :
    pairedSum f xs = false := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    change bx (bx (f a false) (f a true)) (pairedSum f as) = false
    rw [h a, ih]
    cases f a true <;> rfl

-- The four-term parity relation needed for linearity of a finite parity sum.
theorem parity_distrib (a b c d : Bool) :
    bx (bx a b) (bx c d) = bx (bx a c) (bx b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

#print axioms plus_assoc
#print axioms plus_swap_middle
#print axioms plus_cancel_shift
#print axioms extend_additive
#print axioms first_eval
#print axioms second_eval
#print axioms pairedSum_zero
#print axioms parity_distrib
end W163DegreeBarrier
