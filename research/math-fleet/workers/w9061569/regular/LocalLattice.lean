import Mathlib

namespace Erdos552

-- The pairing of two p-divisible integral vectors is p²-divisible.
theorem local_second_divisibility {ι : Type*} [Fintype ι]
    (p : ℤ) (x y : ι → ℤ)
    (hx : ∀ i, p ∣ x i) (hy : ∀ i, p ∣ y i) :
    p^2 ∣ ∑ i, x i * y i := by
  classical
  choose a ha using hx
  choose b hb using hy
  refine ⟨∑ i, a i * b i, ?_⟩
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha i, hb i]
  ring

-- The first-derivative pairing is independent of a change of lift.
theorem local_lift_difference (p x y u v a b c : ℤ)
    (hx : x = p*a) (hy : y = p*b) :
    p ∣ u*y + x*v + p*c := by
  refine ⟨u*b+a*v+c, ?_⟩
  rw [hx, hy]
  ring

-- Explicit F3 form I4 + J4.  Finite reflection is kernel reduction only.
def localB3 (a b c d e f g h : Fin 3) : ℕ :=
  (a.val*e.val+b.val*f.val+c.val*g.val+d.val*h.val+
    (a.val+b.val+c.val+d.val)*(e.val+f.val+g.val+h.val)) % 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local_mod3_isotropic_pair :
    ∀ a b c d e f g h : Fin 3,
    localB3 a b c d a b c d = 0 →
    localB3 e f g h e f g h = 0 →
    localB3 a b c d e f g h = 0 →
    (a=0 ∧ b=0 ∧ c=0 ∧ d=0) ∨
    (e=0 ∧ f=0 ∧ g=0 ∧ h=0) ∨
    (a=e ∧ b=f ∧ c=g ∧ d=h) ∨
    ((a.val+e.val)%3=0 ∧ (b.val+f.val)%3=0 ∧
      (c.val+g.val)%3=0 ∧ (d.val+h.val)%3=0) := by decide

theorem local_mod3_cyclotomic_no_root :
    ∀ x : Fin 3, (x.val*x.val+x.val+2)%3 ≠ 0 := by decide

#print axioms Erdos552.local_second_divisibility
#print axioms Erdos552.local_lift_difference
#print axioms Erdos552.local_mod3_isotropic_pair
#print axioms Erdos552.local_mod3_cyclotomic_no_root

end Erdos552
