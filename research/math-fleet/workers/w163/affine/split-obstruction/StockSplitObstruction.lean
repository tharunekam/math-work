import Lean

namespace W163.SplitObstruction

set_option maxHeartbeats 2000000

theorem cancelMid (x y z : Bool) : (x ^^ y) = (y ^^ z) → x = z := by
  cases x <;> cases y <;> cases z <;> decide

theorem rowSolve (u v w z r s : Bool) :
    (u ^^ v) = r → (r ^^ s) = (w ^^ z) →
    s = ((u ^^ w) ^^ (v ^^ z)) := by
  cases u <;> cases v <;> cases w <;> cases z <;> cases r <;> cases s <;> decide

theorem colSolve (u v w s : Bool) : (v ^^ w) = s →
    s = ((u ^^ v) ^^ (u ^^ w)) := by
  cases u <;> cases v <;> cases w <;> cases s <;> decide

def gridPotential {A B : Type} (r : A → A → B → Bool)
    (c : A → B → B → Bool) (a0 : A) (b0 : B) (a : A) (b : B) : Bool :=
  (r a0 a b0) ^^ (c a b0 b)

theorem rowPotential {A B : Type} (r : A → A → B → Bool)
    (c : A → B → B → Bool) (a0 a a' : A) (b0 b : B)
    (hrow : (r a0 a b0 ^^ r a0 a' b0) = r a a' b0)
    (hrect : (r a a' b0 ^^ r a a' b) = (c a b0 b ^^ c a' b0 b)) :
    r a a' b = (gridPotential r c a0 b0 a b ^^ gridPotential r c a0 b0 a' b) := by
  exact rowSolve _ _ _ _ _ _ hrow hrect

theorem colPotential {A B : Type} (r : A → A → B → Bool)
    (c : A → B → B → Bool) (a0 a : A) (b0 b b' : B)
    (hcol : (c a b0 b ^^ c a b0 b') = c a b b') :
    c a b b' = (gridPotential r c a0 b0 a b ^^ gridPotential r c a0 b0 a b') := by
  exact colSolve _ _ _ _ hcol

theorem gridFiberConst {A B S : Type} (sigma : A → B → S)
    (g : S → S → Bool) (p : A → B → Bool)
    (hsym : ∀ x y, g x y = g y x)
    (hrow : ∀ a a' b, g (sigma a b) (sigma a' b) = (p a b ^^ p a' b))
    (hcol : ∀ a b b', g (sigma a b) (sigma a b') = (p a b ^^ p a b'))
    (a a' : A) (b b' : B) (h : sigma a b = sigma a' b') : p a b = p a' b' := by
  have h1 := hrow a a' b
  have h2 := hcol a' b b'
  rw [← h, hsym (sigma a' b) (sigma a b), h1] at h2
  exact cancelMid _ _ _ h2

theorem fiberContrast (x y z u v e : Bool) :
    (e ^^ u) = (x ^^ y) → (e ^^ v) = (y ^^ z) → (x ^^ z) = (u ^^ v) := by
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> cases e <;> decide

#print axioms cancelMid
#print axioms rowSolve
#print axioms colSolve
#print axioms rowPotential
#print axioms colPotential
#print axioms gridFiberConst
#print axioms fiberContrast
end W163.SplitObstruction
