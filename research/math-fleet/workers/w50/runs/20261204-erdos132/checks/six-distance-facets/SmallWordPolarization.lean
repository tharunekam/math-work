import RhombusPolarization

namespace Erdos132.SmallWordPolarization
open Erdos132.RhombusPolarization (Plane same_midpoint polarization)

def key {n : Nat} (w : Nat) (i j : Fin n) : Nat :=
  if i=j then 8 else
    let a := min i.val j.val
    let b := max i.val j.val
    w / 8^(a*(2*n-1-a)/2+b-a-1) % 8

def Measured {n : Nat} (word : Nat) (p : Fin n ↪ Plane) (v : Nat → ℝ) : Prop :=
  ∀ i j, dist (p i) (p j)^2=if i=j then 0 else v (key word i j)

noncomputable def square {n : Nat} (w : Nat) (v : Nat → ℝ) (i j : Fin n) : ℝ :=
  if i=j then 0 else v (key w i j)

def EqualSides {n : Nat} (w : Nat) (a b c d : Fin n) : Prop :=
  a≠b ∧ c≠d ∧ c≠a ∧ c≠b ∧ d≠a ∧ d≠b ∧
    key w c a=key w c b ∧ key w c a=key w d a ∧ key w c a=key w d b

instance {n : Nat} (w : Nat) (a b c d : Fin n) : Decidable (EqualSides w a b c d) := by
  unfold EqualSides
  infer_instance

/-- Equal cross edges determine a common midpoint. Distances to two pins
then give a linear identity in the raw square values. -/
theorem grounded {n w : Nat} {p : Fin n ↪ Plane} {v : Nat → ℝ} (measured : Measured w p v)
    (a b c d x y : Fin n) (sides : EqualSides w a b c d) :
    square w v a x+square w v b x-square w v c x-square w v d x =
    square w v a y+square w v b y-square w v c y-square w v d y := by
  obtain ⟨ab,cd,ca,cb,da,db,e1,e2,e3⟩ := sides
  have same {i j : Fin n} (ij : i≠j) (sameKey : key w c a=key w i j) :
      dist (p i) (p j)=dist (p c) (p a) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [measured i j,measured c a,if_neg ij,if_neg ca,sameKey]
  have mid := same_midpoint (p.injective.ne ab) (p.injective.ne cd) rfl (same cb e1) (same da e2) (same db e3)
  have read (i j : Fin n) : dist (p i) (p j)^2=square w v i j := measured i j
  simpa only [read] using polarization mid (p x) (p y)

end Erdos132.SmallWordPolarization
#print axioms Erdos132.SmallWordPolarization.grounded
