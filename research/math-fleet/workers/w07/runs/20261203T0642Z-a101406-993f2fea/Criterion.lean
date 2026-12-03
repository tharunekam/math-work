import OMAReductions.R_oeis_a101406_R1

/-!
The Gaussian Frobenius and reduction lemmas below are adapted from
MBMMurad's accepted proof of oeis-a304916.R1.H2 (PR #135728).
-/

namespace A101406

abbrev Quad (p : ℕ) := QuadraticAlgebra (ZMod p) (-1) 0

theorem omega_sq (p : ℕ) : (QuadraticAlgebra.omega : Quad p) ^ 2 = -1 := by
  rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp

theorem omega_four (p : ℕ) : (QuadraticAlgebra.omega : Quad p) ^ 4 = 1 := by
  calc
    (QuadraticAlgebra.omega : Quad p) ^ 4 =
        ((QuadraticAlgebra.omega : Quad p) ^ 2) ^ 2 := by rw [← pow_mul]
    _ = 1 := by rw [omega_sq]; simp

theorem omega_pow_of_mod_four_one (p : ℕ) (hp : p % 4 = 1) :
    (QuadraticAlgebra.omega : Quad p) ^ p = QuadraticAlgebra.omega := by
  have he : p = 4 * (p / 4) + 1 := by omega
  calc
    (QuadraticAlgebra.omega : Quad p) ^ p =
        (QuadraticAlgebra.omega : Quad p) ^ (4 * (p / 4) + 1) :=
      congrArg (fun n : ℕ => (QuadraticAlgebra.omega : Quad p) ^ n) he
    _ = QuadraticAlgebra.omega := by rw [pow_add, pow_mul, omega_four]; simp

theorem omega_pow_of_mod_four_three (p : ℕ) (hp : p % 4 = 3) :
    (QuadraticAlgebra.omega : Quad p) ^ p = -QuadraticAlgebra.omega := by
  have he : p = 4 * (p / 4) + 3 := by omega
  have hthree : (QuadraticAlgebra.omega : Quad p) ^ 3 = -QuadraticAlgebra.omega := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, omega_sq]
    simp
  calc
    (QuadraticAlgebra.omega : Quad p) ^ p =
        (QuadraticAlgebra.omega : Quad p) ^ (4 * (p / 4) + 3) :=
      congrArg (fun n : ℕ => (QuadraticAlgebra.omega : Quad p) ^ n) he
    _ = -QuadraticAlgebra.omega := by
      rw [pow_add, pow_mul, omega_four, hthree]
      simp

theorem decompose {p : ℕ} (z : Quad p) :
    z = algebraMap (ZMod p) (Quad p) z.re +
      algebraMap (ZMod p) (Quad p) z.im * QuadraticAlgebra.omega := by
  ext <;> simp

theorem pow_prime {p : ℕ} (hp : p.Prime) (z : Quad p) :
    z ^ p = algebraMap (ZMod p) (Quad p) z.re +
      algebraMap (ZMod p) (Quad p) z.im * (QuadraticAlgebra.omega : Quad p) ^ p := by
  let : Fact p.Prime := ⟨hp⟩
  let : CharP (Quad p) p :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  calc
    z ^ p = (algebraMap (ZMod p) (Quad p) z.re +
        algebraMap (ZMod p) (Quad p) z.im * QuadraticAlgebra.omega) ^ p :=
      congrArg (fun w : Quad p => w ^ p) (decompose z)
    _ = _ := by
      rw [add_pow_char, mul_pow]
      simp only [← map_pow, ZMod.pow_card]

theorem pow_prime_of_mod_four_one {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1)
    (z : Quad p) : z ^ p = z := by
  rw [pow_prime hp, omega_pow_of_mod_four_one p hmod]
  exact (decompose z).symm

theorem pow_prime_of_mod_four_three {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3)
    (z : Quad p) : z ^ p = star z := by
  rw [pow_prime hp, omega_pow_of_mod_four_three p hmod]
  ext <;> simp

theorem mul_star_eq_one {p : ℕ} (z : Quad p) (hz : z.norm = 1) :
    z * star z = 1 := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hz, map_one]

theorem norm_one_pow_pred {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p - 1) = 1 := by
  have hnorm := mul_star_eq_one z hz
  calc
    z ^ (p - 1) = z ^ (p - 1) * (z * star z) := by rw [hnorm, mul_one]
    _ = (z ^ (p - 1) * z) * star z := by rw [mul_assoc]
    _ = z ^ p * star z := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    _ = 1 := by rw [pow_prime_of_mod_four_one hp hmod, hnorm]

theorem norm_one_pow_succ {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p + 1) = 1 := by
  rw [pow_succ, pow_prime_of_mod_four_three hp hmod, mul_comm]
  exact mul_star_eq_one z hz

theorem norm_one_pow_pred_or_pow_succ {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p - 1) = 1 ∨ z ^ (p + 1) = 1 := by
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rcases hmod with hmod | hmod
  · exact Or.inl (norm_one_pow_pred hp hmod z hz)
  · exact Or.inr (norm_one_pow_succ hp hmod z hz)

theorem norm_one_pow_pred_or_pow_succ_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p - 1) = 1 ∨ z ^ (p + 1) = 1 :=
  norm_one_pow_pred_or_pow_succ hp (hp.odd_of_ne_two hp2) z hz

def reduce {N p : ℕ} (h : p ∣ N) : Quad N →+* Quad p where
  toFun z := ⟨ZMod.castHom h (ZMod p) z.re, ZMod.castHom h (ZMod p) z.im⟩
  map_zero' := by ext <;> simp [-ZMod.castHom_apply]
  map_one' := by
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, -ZMod.castHom_apply]
  map_add' z w := by ext <;> simp [-ZMod.castHom_apply]
  map_mul' z w := by ext <;> simp [-ZMod.castHom_apply]

theorem norm_reduce {N p : ℕ} (h : p ∣ N) (z : Quad N) :
    (reduce h z).norm = ZMod.castHom h (ZMod p) z.norm := by
  simp [reduce, QuadraticAlgebra.norm_def, -ZMod.castHom_apply]

/-- A norm-one Gaussian residue certifies primality of `x*(x-1)-1`
when its image at every prime divisor has prime-power order `x`. -/
theorem prime_of_gaussian (k n x N : ℕ) (hk : k.Prime) (hn : 0 < n)
    (hx : x = k ^ n) (hx3 : 3 ≤ x) (hN : N + 1 = x * (x - 1))
    (z : Quad N) (hnorm : z.norm = 1) (hpow : z ^ x = 1)
    (hg : Nat.Coprime N (z ^ (x / k) - 1).norm.val) : N.Prime := by
  have hmin : 6 ≤ x * (x - 1) := Nat.mul_le_mul hx3 (by omega : 2 ≤ x - 1)
  have hNgt : 1 < N := by omega
  by_contra hnot
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ N := Nat.minFac_dvd N
  have hsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  have hp2 : p ≠ 2 := by
    intro htwo
    rw [htwo] at hd
    have heven : 2 ∣ x * (x - 1) := by
      by_cases he : 2 ∣ x
      · exact dvd_mul_of_dvd_left he _
      · exact dvd_mul_of_dvd_right (by omega : 2 ∣ x - 1) _
    rw [← hN] at heven
    omega
  let w : Quad p := reduce hd z
  have hwnorm : w.norm = 1 := by
    change (reduce hd z).norm = 1
    rw [norm_reduce, hnorm, map_one]
  have hwpow : w ^ x = 1 := by
    simpa only [w, map_pow, map_one] using congrArg (reduce hd) hpow
  have hwshort : w ^ (x / k) ≠ 1 := by
    intro hone
    let : NeZero N := ⟨by omega⟩
    let a := (z ^ (x / k) - 1).norm
    have hzero : ZMod.castHom hd (ZMod p) a = 0 := by
      change ZMod.castHom hd (ZMod p) (z ^ (x / k) - 1).norm = 0
      rw [← norm_reduce, map_sub, map_pow, map_one, ← show w = reduce hd z from rfl,
        hone, sub_self]
      simp
    have hcast : (a.val : ZMod p) = 0 := by
      rw [← map_natCast (ZMod.castHom hd (ZMod p)), ZMod.natCast_zmod_val, hzero]
    have hgcd : Nat.gcd N a.val = 1 := hg
    have hpone : p ∣ 1 := by
      rw [← hgcd]
      exact Nat.dvd_gcd hd ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
    exact hp.ne_one (Nat.dvd_one.mp hpone)
  have horder : orderOf w = x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hdiv : x / k = k ^ m := by rw [hx, pow_succ, Nat.mul_div_cancel _ hk.pos]
    rw [hdiv] at hwshort
    let : Fact k.Prime := ⟨hk⟩
    rw [hx] at hwpow ⊢
    exact orderOf_eq_prime_pow hwshort hwpow
  have hxle : x ≤ p + 1 := by
    rcases norm_one_pow_pred_or_pow_succ_of_ne_two hp hp2 w hwnorm with h | h
    · have hdiv := orderOf_dvd_of_pow_eq_one h
      rw [horder] at hdiv
      have hpred : 0 < p - 1 := by have := hp.two_le; omega
      have := Nat.le_of_dvd hpred hdiv
      omega
    · exact Nat.le_of_dvd (by omega) (horder ▸ orderOf_dvd_of_pow_eq_one h)
  have hplt : p < x := by
    by_contra! hxp
    have hle := Nat.pow_le_pow_left hxp 2
    have hlt : x * (x - 1) < x ^ 2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have heq : x - 1 = p := by omega
  have hsucc : p ∣ N + 1 := by rw [hN, heq]; exact Nat.dvd_mul_left p x
  have hone : p ∣ 1 := by simpa using Nat.dvd_sub hsucc hd
  exact hp.ne_one (Nat.dvd_one.mp hone)

end A101406
