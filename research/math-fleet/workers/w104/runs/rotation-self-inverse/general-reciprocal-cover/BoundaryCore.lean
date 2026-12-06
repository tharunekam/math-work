import Mathlib

/-! W104/W23: algebraic residue obstruction for the reciprocal Kummer cover.
This is an auxiliary candidate, not a formal curve or H4 theorem. -/
namespace MathFleet.W104.ReciprocalCover

/-- A ratio of two elements of the fixed subgroup cannot be a nontrivial
C-th power with B-torsion, because the two subgroup orders are coprime. -/
theorem boundary_ratio_eq {F : Type*} [Field F] (a b u : F)
    (A B C : Nat) (hApos : 0 < A) (hcop : Nat.Coprime A B)
    (ha : a^A = 1) (hb : b^A = 1) (hu : u^(C*B) = 1)
    (hc : u^C = a/b) : a = b := by
  have hb0 : b ≠ 0 := by
    intro hz
    have hz' : b^A = 0 := by rw [hz, zero_pow (Nat.ne_of_gt hApos)]
    exact zero_ne_one (hz'.symm.trans hb)
  have h1 : (a/b)^A = 1 := by rw [div_pow, ha, hb, div_self one_ne_zero]
  have h2 : (a/b)^B = 1 := by
    calc
      (a/b)^B = (u^C)^B := by rw [hc]
      _ = u^(C*B) := (pow_mul u C B).symm
      _ = 1 := hu
  have hg : Nat.gcd A B = 1 := hcop
  have hd : orderOf (a/b) ∣ Nat.gcd A B :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  rw [hg] at hd
  have ho : orderOf (a/b) = 1 := Nat.dvd_one.mp hd
  have hratio : a/b = 1 := by simpa only [ho, pow_one] using pow_orderOf_eq_one (a/b)
  simpa only [one_mul] using (div_eq_iff hb0).mp hratio

def genus (C h : Nat) : Nat :=
  1 + (2^(h-1)-1)*C^3 - 2^(h-1)*C^2

def strictTest (Q C h : Nat) : Prop :=
  C^3 < Q+1 ∧ 4*(genus C h)^2*Q < (Q+1-C^3)^2

theorem rank_two_28 : strictTest (2^28) 15 2 := by
  unfold strictTest genus
  decide +kernel

theorem rank_two_32 : strictTest (2^32) 15 2 := by
  unfold strictTest genus
  decide +kernel

theorem rank_two_44 : strictTest (2^44) 15 2 := by
  unfold strictTest genus
  decide +kernel

theorem rank_three_36 : strictTest (2^36) 35 3 := by
  unfold strictTest genus
  decide +kernel

end MathFleet.W104.ReciprocalCover
#print axioms MathFleet.W104.ReciprocalCover.boundary_ratio_eq
#print axioms MathFleet.W104.ReciprocalCover.rank_two_28
#print axioms MathFleet.W104.ReciprocalCover.rank_two_32
#print axioms MathFleet.W104.ReciprocalCover.rank_two_44
#print axioms MathFleet.W104.ReciprocalCover.rank_three_36
