import SampledSidonScales
import Mathlib.Tactic

/-!
# Admissible pairs of exponents for sampled Sidon blocks

For integers `v < u ≤ 2v`, a current mass on scale `t^u` and a
retained block of size `t^(2v)` fit into a radius of order
`t^(2(u+v))`. Integer dyadic degrees track the next stage without roots.
-/

namespace DenseSidon.SampledFamily

open DenseSidon.SampledScales

structure Exponents where
  u : ℕ
  v : ℕ
  positive : 0 < v
  sparse : v < u
  growth : u ≤ 2*v

namespace Exponents

def height (e : Exponents) : ℕ := 2*(e.u+e.v)

def next (e : Exponents) (a : ℕ) : ℕ := (2*e.v*a)/e.u + 1

theorem next_interval (e : Exponents) (a : ℕ) :
    2*e.v*a + 1 ≤ e.u * e.next a ∧ e.u * e.next a ≤ 2*e.v*a + e.u := by
  have hu := Nat.lt_trans e.positive e.sparse
  have rem := Nat.mod_lt (2*e.v*a) hu
  have eq := Nat.mod_add_div (2*e.v*a) e.u
  simp only [next, Nat.mul_add, Nat.mul_one]
  omega

theorem next_strict (e : Exponents) (a : ℕ) : a < e.next a := by
  have lo := (e.next_interval a).1
  by_contra! h
  have m := Nat.mul_le_mul_left e.u h
  have n := Nat.mul_le_mul_right a e.growth
  omega

theorem scale_doubles (e : Exponents) (a : ℕ) : 2*scale a ≤ scale (e.next a) := by
  calc
    2*scale a = (2:ℕ)^(1+a) := by simp [scale, Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := e.next_strict a; omega)

theorem next_mass_range (e : Exponents) (a : ℕ) :
    2*(scale a)^(2*e.v) ≤ (scale (e.next a))^e.u ∧
      (scale (e.next a))^e.u ≤ (2:ℕ)^e.u*(scale a)^(2*e.v) := by
  obtain ⟨lo, hi⟩ := e.next_interval a
  have flip : (e.next a)*e.u = e.u*e.next a := Nat.mul_comm _ _
  have swap : a*(2*e.v) = 2*e.v*a := Nat.mul_comm _ _
  constructor
  · calc
      2*(scale a)^(2*e.v) = (2:ℕ)^1 * ((2:ℕ)^a)^(2*e.v) := rfl
      _ = (2:ℕ)^(1+a*(2*e.v)) := by rw [Nat.pow_add, Nat.pow_mul]
      _ ≤ (2:ℕ)^((e.next a)*e.u) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := Nat.pow_mul _ _ _
  · calc
      (scale (e.next a))^e.u = (2:ℕ)^((e.next a)*e.u) := (Nat.pow_mul _ _ _).symm
      _ ≤ (2:ℕ)^(e.u+a*(2*e.v)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [Nat.pow_add, Nat.pow_mul]

theorem fit_parameter (e : Exponents) {t m : ℕ} (scaleLarge : 2^e.u ≤ t)
    (mass : t^e.u ≤ 2^e.u*m) : t^e.v ≤ m := by
  have c : 0<(2:ℕ)^e.u := Nat.pow_pos (by decide)
  have tp : 0<t := c.trans_le scaleLarge
  have low : 2^e.u*t^e.v ≤ t^e.u := calc
    _ ≤ t*t^e.v := Nat.mul_le_mul_right _ scaleLarge
    _ = t^(e.v+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right tp e.sparse
  exact le_of_not_gt (fun h => (not_lt_of_ge (low.trans mass)) (Nat.mul_lt_mul_of_pos_left h c))

theorem next_mass (e : Exponents) {a m : ℕ} (old : m ≤ (scale a)^e.u) :
    (scale (e.next a))^e.u ≤ 2^e.u*(m+(scale a)^(2*e.v)) ∧
      m+(scale a)^(2*e.v) ≤ (scale (e.next a))^e.u := by
  have tp : 0<scale a := Nat.pow_pos (by decide)
  have smaller := old.trans (Nat.pow_le_pow_right tp e.growth)
  obtain ⟨lower, upper⟩ := e.next_mass_range a
  constructor
  · exact upper.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · omega

theorem prime_for_step (e : Exponents) {t : ℕ} (tp : 0<t) :
    ∃ p : ℕ, p.Prime ∧ 4*t^(e.u+e.v)+1 ≤ p-1 ∧ p*p ≤ 144*t^e.height := by
  obtain ⟨p,hp,above,below⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (4*t^(e.u+e.v)+1) (by omega)
  have nonzero : 0<t^(e.u+e.v) := Nat.pow_pos tp
  have cap : p≤12*t^(e.u+e.v) := by omega
  refine ⟨p,hp,by omega,(Nat.mul_le_mul cap cap).trans_eq ?_⟩
  have ex : e.height = (e.u+e.v)+(e.u+e.v) := by simp [height, two_mul]
  rw [ex, Nat.pow_add t (e.u+e.v) (e.u+e.v)]
  ring

theorem radius_step (e : Exponents) (a : ℕ) :
    1024*(scale a)^e.height ≤ 128*(scale (e.next a))^e.height := by
  have h : 3 ≤ e.height := by have := e.positive; have := e.sparse; dsimp [height]; omega
  have coeff : 8 ≤ (2:ℕ)^e.height := Nat.pow_le_pow_right (by decide : 0<2) h
  have grow := Nat.pow_le_pow_left (e.scale_doubles a) e.height
  rw [Nat.mul_pow] at grow
  have m := Nat.mul_le_mul_right ((scale a)^e.height) coeff
  omega

theorem regular (e : Exponents) {N t m : ℕ} (ht : N ≤ 1024*t^e.height)
    (hm : t^e.u ≤ 2^e.u*m) :
    N^e.u ≤ (1024^e.u*(2^e.u)^e.height)*m^e.height := by
  calc
    _ ≤ (1024*t^e.height)^e.u := Nat.pow_le_pow_left ht _
    _ = 1024^e.u*(t^e.u)^e.height := by
      rw [Nat.mul_pow, ←Nat.pow_mul, ←Nat.pow_mul, Nat.mul_comm e.height e.u]
    _ ≤ 1024^e.u*(2^e.u*m)^e.height := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ = _ := by rw [Nat.mul_pow, Nat.mul_assoc]

theorem peak (e : Exponents) {N t m : ℕ} (ht : N ≤ 1024*t^e.height)
    (hm : t^(2*e.v) ≤ m) :
    N^e.v ≤ 1024^e.v*m^(e.u+e.v) := by
  have ex : e.height*e.v = (2*e.v)*(e.u+e.v) := by dsimp [height]; ring
  calc
    _ ≤ (1024*t^e.height)^e.v := Nat.pow_le_pow_left ht _
    _ = 1024^e.v*(t^(2*e.v))^(e.u+e.v) := by
      rw [Nat.mul_pow, ←Nat.pow_mul, ←Nat.pow_mul, ex]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)

end Exponents
end DenseSidon.SampledFamily

#print axioms DenseSidon.SampledFamily.Exponents.next_mass_range
#print axioms DenseSidon.SampledFamily.Exponents.fit_parameter
#print axioms DenseSidon.SampledFamily.Exponents.regular
#print axioms DenseSidon.SampledFamily.Exponents.peak
