prelude
import MixedRadixSidon
import Init.Data.List.Lemmas
import Init.Data.Nat.Coprime

namespace DenseSidon.MixedRadix

def coprimeChain : List Nat → Prop
  | [] => True
  | q::qs => Nat.Coprime q qs.prod ∧ coprimeChain qs

private theorem product_dvd {d : Nat} (qs : List Nat) (h : coprimeChain qs)
    (each : ∀ q, q∈qs → q∣d) : qs.prod ∣ d := by
  induction qs with
  | nil => exact Nat.one_dvd _
  | cons q qs ih =>
    exact h.1.mul_dvd_of_dvd_of_dvd (each q (List.mem_cons_self ..))
      (ih h.2 (fun r hr => each r (List.mem_cons_of_mem q hr)))

/-- Different labels sharing all residues require a modulus product no larger
than their larger label. The moduli need only be successively coprime. -/
theorem residue_product_bound (qs : List Nat) (h : coprimeChain qs) {a b : Nat}
    (mods : ∀ q, q∈qs → a%q=b%q) (ne : a≠b) : qs.prod ≤ max a b := by
  have compare (x y : Nat) (m : ∀ q, q∈qs → x%q=y%q) (large : y<x) : qs.prod ≤ x := by
    have div : qs.prod ∣ x-y := product_dvd qs h (fun q hq =>
      Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (m q hq)))
    exact Nat.le_trans (Nat.le_of_dvd (by omega) div) (Nat.sub_le _ _)
  by_cases ab : a<b
  · exact Nat.le_trans (compare b a (fun q hq => (mods q hq).symm) ab) (Nat.le_max_right _ _)
  · exact Nat.le_trans (compare a b mods (by omega)) (Nat.le_max_left _ _)

/-- Discrete exponent coding turns equality of digit sums into equality of
products of prime labels modulo the digit base. -/
theorem residue_of_digit_sum {q g a b c d u v x y : Nat}
    (h1 : a%q=g^u%q) (h2 : b%q=g^v%q) (h3 : c%q=g^x%q) (h4 : d%q=g^y%q)
    (sum : u+v=x+y) : (a*b)%q=(c*d)%q := by
  calc
    (a*b)%q = ((g^u%q)*(g^v%q))%q := by rw [Nat.mul_mod a b q,h1,h2]
    _ = (g^(u+v))%q := by rw [Nat.pow_add,Nat.mul_mod (g^u) (g^v) q]
    _ = (g^(x+y))%q := by rw [sum]
    _ = ((g^x%q)*(g^y%q))%q := by rw [Nat.pow_add,Nat.mul_mod]
    _ = (c*d)%q := by rw [Nat.mul_mod c d q,h3,h4]

private theorem product_height {a b X Y : Nat} (ha : a^21 ≤ 2^(8*X))
    (hb : b^21 ≤ 2^(8*Y)) : (a*b)^21 ≤ 2^(8*(X+Y)) := by
  rw [Nat.mul_pow,Nat.mul_add,Nat.pow_add]
  exact Nat.mul_le_mul ha hb

private theorem exponent_gap {M X V : Nat} (lo : 2^X < M) (hi : M^21 ≤ 2^V) :
    21*X < V := by
  have h := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left lo (by decide : 21 ≠ 0)) hi
  rw [← Nat.pow_mul] at h
  by_cases back : V ≤ X*21
  · have opp := Nat.pow_le_pow_right (by decide : 0<2) back
    exact False.elim ((Nat.not_lt_of_ge opp) h)
  · omega

/-- Cilleruelo's height obstruction at exponent 8/21, in natural powers. The
two assumptions on residues are the low and high digit ranges of Proposition 2.
Thus a collision with four different prime labels cannot occur at these heights. -/
theorem two_range_rigidity (low high : List Nat) (cl : coprimeChain low)
    (ch : coprimeChain high) (X Y a b c d : Nat) (order : Y ≤ X)
    (small : 2^Y < low.prod) (large : 2^(X-Y) < high.prod)
    (ha : a^21 ≤ 2^(8*X)) (hc : c^21 ≤ 2^(8*X))
    (hb : b^21 ≤ 2^(8*Y)) (hd : d^21 ≤ 2^(8*Y))
    (p_low : ∀ q, q∈low → (a*b)%q=(c*d)%q)
    (p_high : ∀ q, q∈high → a%q=c%q) : a=c ∨ a*b=c*d := by
  by_cases e : a=c
  · exact Or.inl e
  by_cases f : a*b=c*d
  · exact Or.inr f
  have hlow := Nat.lt_of_lt_of_le small (residue_product_bound low cl p_low f)
  have hhigh := Nat.lt_of_lt_of_le large (residue_product_bound high ch p_high e)
  have lmax : (max (a*b) (c*d))^21 ≤ 2^(8*(X+Y)) := by
    by_cases le : a*b ≤ c*d
    · rw [Nat.max_eq_right le]; exact product_height hc hd
    · rw [Nat.max_eq_left (by omega)]; exact product_height ha hb
  have umax : (max a c)^21 ≤ 2^(8*X) := by
    by_cases le : a≤c
    · rw [Nat.max_eq_right le]; exact hc
    · rw [Nat.max_eq_left (by omega)]; exact ha
  have yl := exponent_gap hlow lmax
  have xu := exponent_gap hhigh umax
  exact False.elim (excluded_scale_eight_twenty_one X Y (by omega) (by omega))

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.residue_of_digit_sum
#print axioms DenseSidon.MixedRadix.two_range_rigidity
