import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Lemmas

namespace W122.DenominatorIndex

theorem cleared_gap_bound (n b d k : Nat) (h : b*(d*k)^2<n) :
    k^2*(d^2*b)≤n-1 := by
  have he : b*(d*k)^2=k^2*(d^2*b) := by grind
  omega

theorem denominator_quotient (n b d k : Nat) (hb : 0<b) (hd : 0<d)
    (h : b*(d*k)^2<n) : k^2≤(n-1)/(d^2*b) := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.pow_pos hd) hb)).2
  exact cleared_gap_bound n b d k h

theorem common_key (g u v : Nat) : (g*u)*v=(g*v)*u := by grind

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => f (iter f n x)

theorem every_iterate {α : Type} (f : α → α) (G : α → Prop)
    (closed : ∀ x, G (f x) → G x) (n : Nat) (x : α) : G (iter f n x) → G x := by
  induction n with
  | zero => exact fun h => h
  | succ n ih => exact fun h => ih (closed _ h)

#print axioms cleared_gap_bound
#print axioms denominator_quotient
#print axioms common_key
#print axioms every_iterate
end W122.DenominatorIndex
