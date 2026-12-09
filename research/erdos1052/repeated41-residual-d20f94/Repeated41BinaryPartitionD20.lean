import Repeated41TailPrimeIndexOrderD20

namespace Repeated41BinaryPartitionD20

open Repeated41Tail1913Structure

private theorem root_iff (p v : ℕ) : p ∣ 4^v+1 ↔ (4 : ZMod p)^v = -1 := by
  constructor
  · intro h
    have z := (ZMod.natCast_eq_zero_iff (4^v+1) p).mpr h
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  · intro h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    simp [h]

private theorem halfpow {p v : ℕ} (h : (4 : ZMod p)^v = -1) :
    (2 : ZMod p)^(2*v) = -1 := by
  rwa [pow_mul, show (2 : ZMod p)^2 = 4 by norm_num]

private theorem fullpow {p v : ℕ} (h : (4 : ZMod p)^v = -1) :
    (2 : ZMod p)^(4*v) = 1 := by
  rw [show 4*v = (2*v)*2 by omega, pow_mul, halfpow h]
  norm_num

private theorem sign_ne {p u : ℕ} (hp : p.Prime) (odd : u % 2 = 1)
    (root : p ∣ 4^u+1) : (-1 : ZMod p) ≠ 1 := by
  intro eq
  have z : (2 : ZMod p) = 0 := by linear_combination -eq
  have pd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
  rcases (Nat.dvd_prime Nat.prime_two).mp pd with one | rfl
  · exact hp.ne_one one
  · have hh := (root_iff _ _).mp root
    rw [show (4 : ZMod 2) = 0 by decide, zero_pow (by omega : u ≠ 0)] at hh
    exact (by decide : (0 : ZMod 2) ≠ -1) hh

private theorem split_index {u p : ℕ} (hp : p.Prime) (nf : p ≠ 5) (odd : u%2 = 1)
    (factor : p ∣ 4^u+1) : ∃ d : ℕ, 1 < d ∧ d ∣ u ∧ orderOf (2 : ZMod p) = 4*d := by
  have root := (root_iff _ _).mp factor
  have short : ¬orderOf (2 : ZMod p) ∣ 2*u := fun h =>
    sign_ne hp odd factor ((halfpow root).symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  obtain ⟨a, d, ha, hd, eq⟩ := exists_dvd_and_dvd_of_dvd_mul (orderOf_dvd_iff_pow_eq_one.mpr (fullpow root))
  have hh := Nat.mem_divisors.mpr ⟨ha, by decide⟩
  rw [show (4:ℕ).divisors = {1,2,4} by decide] at hh
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl
  · rw [eq, one_mul] at short
    exact False.elim (short (dvd_mul_of_dvd_right hd 2))
  · rw [eq] at short
    exact False.elim (short (Nat.mul_dvd_mul_left 2 hd))
  · have pos := Nat.pos_of_dvd_of_pos hd (by omega : 0 < u)
    refine ⟨d, ?_, hd, eq⟩
    by_contra! unit
    have one : d = 1 := by omega
    have four : orderOf (2 : ZMod p) ∣ 4 := by rw [eq,one,mul_one]
    have z : (15 : ZMod p) = 0 := by linear_combination (orderOf_dvd_iff_pow_eq_one.mp four)
    have div : p ∣ 3*5 := (ZMod.natCast_eq_zero_iff 15 p).mp (by simpa using z)
    rcases hp.dvd_mul.mp div with three | five
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp three with bad | rfl
      · exact hp.ne_one bad
      · have rem := Nat.mod_eq_zero_of_dvd factor
        rw [Nat.add_mod,Nat.pow_mod,show 4%3 = 1 by decide,one_pow] at rem
        contradiction
    · exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp five).elim hp.ne_one nf

private theorem at_index {d p : ℕ} (hp : p.Prime) (pos : 0 < d)
    (order : orderOf (2 : ZMod p) = 4*d) : (4 : ZMod p)^d = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have full := orderOf_dvd_iff_pow_eq_one.mp (order ▸ dvd_refl (4*d) : orderOf (2 : ZMod p) ∣ 4*d)
  have square : ((2 : ZMod p)^(2*d))^2 = 1 := by
    rw [← pow_mul, show 2*d*2 = 4*d by omega]
    exact full
  have no : (2 : ZMod p)^(2*d) ≠ 1 := by
    intro eq
    have h := orderOf_dvd_iff_pow_eq_one.mpr eq
    rw [order] at h
    have := Nat.le_of_dvd (by omega : 0 < 2*d) h
    omega
  have hn := (sq_eq_one_iff.mp square).resolve_left no
  rwa [pow_mul, show (2 : ZMod p)^2 = 4 by norm_num] at hn

/-- The prime's binary roots occur exactly at the odd multiples of its order index. -/
theorem root_iff_odd_multiple {u p d : ℕ} (hp : p.Prime) (hu : u%2 = 1) (root : p ∣ 4^u+1)
    (pos : 0 < d) (order : orderOf (2 : ZMod p) = 4*d) (v : ℕ) :
    p ∣ 4^v+1 ↔ ∃ k : ℕ, v = d*k ∧ Odd k := by
  have base := at_index hp pos order
  constructor
  · intro factor
    have power := (root_iff _ _).mp factor
    have h := orderOf_dvd_iff_pow_eq_one.mpr (fullpow power)
    rw [order] at h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) h
    refine ⟨k, hk, ?_⟩
    by_contra notOdd
    have evenK : Even k := Nat.not_odd_iff_even.mp notOdd
    rw [hk, pow_mul, base, evenK.neg_one_pow] at power
    exact sign_ne hp hu root power.symm
  · rintro ⟨k, rfl, hk⟩
    apply (root_iff _ _).mpr
    rw [pow_mul, base, hk.neg_one_pow]

/-- Every non-5 prime factor at an odd exponent belongs to one and only one divisor index.
Its order is four times the index, and its complete set of binary exponents consists of the odd multiples. -/
theorem order_partition {u p : ℕ} (hp : p.Prime) (nf : p ≠ 5) (hu : u%2 = 1) (root : p ∣ 4^u+1) :
    ∃! d : ℕ, 1 < d ∧ d ∣ u ∧ Odd d ∧ orderOf (2 : ZMod p) = 4*d ∧
      ∀ v : ℕ, p ∣ 4^v+1 ↔ ∃ k : ℕ, v = d*k ∧ Odd k := by
  obtain ⟨d, pos, hd, order⟩ := split_index hp nf hu root
  have oddD : Odd d := by
    apply Nat.odd_iff.mpr
    obtain ⟨k, hk⟩ := hd
    by_contra ne
    have evenD : d%2 = 0 := by omega
    rw [hk, Nat.mul_mod, evenD, zero_mul] at hu
    contradiction
  refine ⟨d, ⟨pos, hd, oddD, order, root_iff_odd_multiple hp hu root (by omega) order⟩, ?_⟩
  rintro e ⟨_, _, _, orderE, _⟩
  omega

/-- When 3 does not divide the half-exponent, every ordinary root above 15 is one modulo
12 times its unique index, including composite indices. -/
theorem supplier_partition {u p : ℕ} {ordinary : ℕ → Prop} (laws : Laws u ordinary)
    (away : ¬3 ∣ u) (hp : p.Prime) (large : 15 < p) (ordinary_p : ordinary p) (root : p ∣ 4^u+1) :
    ∃! d : ℕ, 1 < d ∧ d ∣ u ∧ Odd d ∧ orderOf (2 : ZMod p) = 4*d ∧ 12*d ∣ p-1 ∧
      ∀ v : ℕ, p ∣ 4^v+1 ↔ ∃ k : ℕ, v = d*k ∧ Odd k := by
  obtain ⟨d, ⟨pos, hd, oddD, order, exps⟩, unique⟩ := order_partition hp (by omega) laws.odd root
  have copD : Nat.Coprime 3 d := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (fun h => away (dvd_trans h hd))
  have cop := (by decide : Nat.Coprime 3 4).mul_right copD
  have succ := (Repeated41TailOrdinaryOrderD20.excludes_anchor_successors laws large ordinary_p).1
  have no3p : ¬3 ∣ p := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have three : 3 ∣ p-1 := by omega
  let : Fact p.Prime := ⟨hp⟩
  have nz : (2 : ZMod p) ≠ 0 := by
    intro h
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p) dv
  have four := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one nz)
  rw [order] at four
  have twelve : 12*d ∣ p-1 := by
    rw [show 12*d = 3*(4*d) by omega]
    exact cop.mul_dvd_of_dvd_of_dvd three four
  refine ⟨d, ⟨pos, hd, oddD, order, twelve, exps⟩, ?_⟩
  rintro e ⟨lo, divides, oddE, orderE, _, all⟩
  exact unique e ⟨lo, divides, oddE, orderE, all⟩

#print axioms root_iff_odd_multiple
#print axioms order_partition
#print axioms supplier_partition
end Repeated41BinaryPartitionD20
