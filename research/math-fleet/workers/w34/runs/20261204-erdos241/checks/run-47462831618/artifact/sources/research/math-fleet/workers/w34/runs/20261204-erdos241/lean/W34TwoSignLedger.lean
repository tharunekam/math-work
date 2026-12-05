import Mathlib

/-! # Signs of two labels above each coordinate -/

open scoped BigOperators

namespace W34TwoSignLedger

def sign (e : Bool) : ℤ := if e then 1 else -1
def plus (e : Bool) : ℤ := if e then 1 else 0
def opposite (e f : Bool) : ℤ := if e=f then 0 else 1
def bothPlus (e f : Bool) : ℤ := if e && f then 1 else 0

theorem sign_square (e f : Bool) : (sign e+sign f)^2=4-4*opposite e f := by
  cases e <;> cases f <;> decide

theorem plus_pair (e f : Bool) : plus e+plus f=2*bothPlus e f+opposite e f := by
  cases e <;> cases f <;> decide

theorem sign_pair (e f : Bool) : sign e+sign f=2*(plus e+plus f)-2 := by
  cases e <;> cases f <;> decide

theorem opposite_iff_sign_sum_zero (e f : Bool) : e ≠ f ↔ sign e+sign f=0 := by
  cases e <;> cases f <;> decide

variable {B : Type*} [Fintype B]

def totalSign (u v : B → Bool) : ℤ := ∑ i : B, (sign (u i)+sign (v i))
def signEnergy (u v : B → Bool) : ℤ := ∑ i : B, (sign (u i)+sign (v i))^2
def totalOpposite (u v : B → Bool) : ℤ := ∑ i : B, opposite (u i) (v i)
def totalPlus (u v : B → Bool) : ℤ := ∑ i : B, (plus (u i)+plus (v i))
def totalBothPlus (u v : B → Bool) : ℤ := ∑ i : B, bothPlus (u i) (v i)

theorem energy_identity (u v : B → Bool) :
    signEnergy u v=4*(Fintype.card B:ℤ)-4*totalOpposite u v := by
  simp only [signEnergy, sign_square, Finset.sum_sub_distrib, ← Finset.mul_sum,
    totalOpposite, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem plus_identity (u v : B → Bool) : totalPlus u v=2*totalBothPlus u v+totalOpposite u v := by
  simp only [totalPlus, plus_pair, Finset.sum_add_distrib, ← Finset.mul_sum,
    totalBothPlus, totalOpposite]

theorem sign_identity (u v : B → Bool) :
    totalSign u v=2*totalPlus u v-2*(Fintype.card B:ℤ) := by
  simp only [totalSign, sign_pair, Finset.sum_sub_distrib, ← Finset.mul_sum,
    totalPlus, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem unique_opposition_of_parseval (u v : B → Bool) (hb : (Fintype.card B:ℤ)≠0)
    (hk : (totalSign u v)^2=2*(Fintype.card B:ℤ)-2)
    (he : (Fintype.card B:ℤ)*signEnergy u v=(totalSign u v)^2+
      ((Fintype.card B:ℤ)-1)*(4*(Fintype.card B:ℤ)-2)) : totalOpposite u v=1 := by
  have hprod : (Fintype.card B:ℤ)*(signEnergy u v-4*((Fintype.card B:ℤ)-1))=0 := by
    linear_combination he + hk
  have hs := (mul_eq_zero.mp hprod).resolve_left hb
  linarith [energy_identity u v]

theorem four_dvd_of_one_opposition (u v : B → Bool) (b : ℤ) (hb : (Fintype.card B:ℤ)=2*b+1)
    (ho : totalOpposite u v=1) : (4:ℤ) ∣ totalSign u v := by
  refine ⟨totalBothPlus u v-b, ?_⟩
  linarith [plus_identity u v, sign_identity u v]

theorem not_power_two_of_four_dvd (m k : ℤ) (hm : 6 ≤ m) (hk : k^2=m-2)
    (h4 : (4:ℤ)∣k) (n : ℕ) : (2:ℤ)^n ≠ m^2-m+2 := by
  intro horder
  obtain ⟨t, rfl⟩ := h4
  have hmeq : m=16*t^2+2 := by nlinarith only [hk]
  have hdiv : (8:ℤ)∣m^2-m+2-4 := by
    refine ⟨32*t^4+6*t^2, ?_⟩
    rw [hmeq]
    ring
  have hlarge : (4 : ℤ) < m^2-m+2 := by nlinarith [sq_nonneg (m-3)]
  have hn : 3 ≤ n := by
    by_contra! h
    interval_cases n <;> norm_num at horder <;> omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  have hdiv' : (8:ℤ)∣m^2-m+2 := by
    refine ⟨(2:ℤ)^j, ?_⟩
    rw [← horder,hj,pow_add]
    ring
  obtain ⟨d,hd⟩ := hdiv
  obtain ⟨e,he⟩ := hdiv'
  omega

theorem nonzero_branch_impossible (u v : B → Bool) (b : ℤ) (hb : (Fintype.card B:ℤ)=2*b+1)
    (hm : 6≤2*(Fintype.card B:ℤ))
    (hk : (totalSign u v)^2=2*(Fintype.card B:ℤ)-2)
    (he : (Fintype.card B:ℤ)*signEnergy u v=(totalSign u v)^2+
      ((Fintype.card B:ℤ)-1)*(4*(Fintype.card B:ℤ)-2))
    (n : ℕ) (horder : (2:ℤ)^n=(2*(Fintype.card B:ℤ))^2-2*(Fintype.card B:ℤ)+2) :
    False := by
  have ho := unique_opposition_of_parseval u v (by omega) hk he
  exact not_power_two_of_four_dvd _ _ hm hk (four_dvd_of_one_opposition u v b hb ho) n horder

end W34TwoSignLedger
