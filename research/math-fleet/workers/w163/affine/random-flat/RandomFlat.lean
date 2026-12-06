import Std

namespace W163.RandomFlat

-- For an elementary abelian two-group, a collision of two translates
-- forces their relative shift into the difference set.
theorem translateCollision {V : Type} (add : V → V → V) (zero : V)
    (assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (self : ∀ a, add a a = zero)
    (zeroL : ∀ a, add zero a = a) (zeroR : ∀ a, add a zero = a)
    (x y s t : V) (h : add x s = add y t) :
    add s t = add x y := by
  calc
    add s t = add (add x x) (add s t) := by rw [self x, zeroL]
    _ = add x (add (add x s) t) := by
      rw [assoc x x (add s t), assoc x s t]
    _ = add x (add (add y t) t) := by rw [h]
    _ = add x y := by rw [assoc y t t, self t, zeroR]

theorem disjointTranslates {V : Type} (add : V → V → V) (zero : V)
    (assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (self : ∀ a, add a a = zero)
    (zeroL : ∀ a, add zero a = a) (zeroR : ∀ a, add a zero = a)
    (S : V → Prop) (s t : V)
    (h : ¬ ∃ x y, S x ∧ S y ∧ add x y = add s t) :
    ¬ ∃ x y, S x ∧ S y ∧ add x s = add y t := by
  rintro ⟨x, y, hx, hy, he⟩
  exact h ⟨x, y, hx, hy,
    (translateCollision add zero assoc self zeroL zeroR x y s t he).symm⟩

-- Normalized cut-space potentials differ by one global bit.
theorem potentialDifference (a b c d : Bool)
    (h : (a ^^ b) = (c ^^ d)) : (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem cutUnique {V : Type} (p q : V → Bool) (a : V)
    (h : ∀ x, (p a ^^ p x) = (q a ^^ q x)) (x : V) :
    (p x ^^ q x) = (p a ^^ q a) := by
  exact (potentialDifference (p a) (p x) (q a) (q x) (h x)).symm

-- Work over integers with six times the dimension obstruction; this
-- avoids truncated subtraction and division in the dimension recurrence.
def rankSix (n d : Int) : Int := n*n - 9*n + 8 + 6*d

theorem rankSixFormula (n d : Int) :
    (n-1)*(n-2) - 6*(n-1-d) = rankSix n d := by
  simp only [rankSix, Int.sub_mul, Int.mul_sub]
  omega

theorem rankSixStep (n d : Int) :
    rankSix (2*n) (d+1) - rankSix n d = 3*(n*n)-9*n+6 := by
  have h : (2*n)*(2*n) = 4*(n*n) := by
    calc
      (2*n)*(2*n) = (2*2)*(n*n) := by ac_rfl
      _ = 4*(n*n) := rfl
  unfold rankSix
  rw [h]
  omega

theorem rankSixIncrement (n d : Int) :
    rankSix (2*n) (d+1) - rankSix n d = 3*((n-1)*(n-2)) := by
  rw [rankSixStep]
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
  omega

#print axioms translateCollision
#print axioms disjointTranslates
#print axioms potentialDifference
#print axioms cutUnique
#print axioms rankSixFormula
#print axioms rankSixStep
#print axioms rankSixIncrement

end W163.RandomFlat
