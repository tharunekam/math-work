import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.CarlitzMonicTrace
import FleetResearch.W23.A401119.CarlitzConicCharacter
import FleetResearch.W23.A401119.CarlitzClosedFactors
import Mathlib

namespace MathFleet.W23.A401119

section

open scoped BigOperators

def carlitzConicPrefix (m : ℕ) : ℕ := [0,0,3,6,3,0,9,42,87,132,213,462,1059].getD m 0

end

section

open scoped BigOperators

theorem carlitz_trace_one {m : ℕ} (hm : 0 < m) : kloTraceSign m 1 = (-1:ℤ)^m := by
  have h : Algebra.trace (ZMod 2) (GaloisField 2 m) 1=m • (1:ZMod 2) := by
    simpa only [map_one,GaloisField.finrank 2 (by omega : m≠0)] using
      (Algebra.trace_algebraMap (R := ZMod 2) (S := GaloisField 2 m) 1)
  change carlitzBit (Algebra.trace (ZMod 2) (GaloisField 2 m) 1) = _
  rw [h,carlitz_bit_smul,show carlitzBit 1 = -1 by decide]

end

section

open scoped BigOperators

theorem carlitz_as_field_sum (m : ℕ) [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    carlitzK m = carlitzFieldSum m := by
  have h (F G : Fintype (GaloisField 2 m)) (D E : DecidableEq (GaloisField 2 m)) :
      @carlitzFieldSum m F D = @carlitzFieldSum m G E := by
    rw [Subsingleton.elim F G,Subsingleton.elim D E]
  exact h _ _ _ _

end

section

open scoped BigOperators

theorem carlitz_kloosterman_eq {m : ℕ} (hm : 0 < m) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] : binaryKloosterman (kloTraceSign m) 1 = carlitzLucas m := by
  rw [←carlitz_exact m hm,carlitz_as_field_sum]
  unfold binaryKloosterman kloSpectral carlitzFieldSum
  rw [←Finset.sum_erase_add Finset.univ (fun x : GaloisField 2 m => kloInvPhase (kloTraceSign m) x *
    kloTraceSign m (1*id x)) (Finset.mem_univ 0)]
  have hz : kloInvPhase (kloTraceSign m) (0:GaloisField 2 m)=0 := by simp [kloInvPhase]
  rw [hz,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro x hx
  have hn := (Finset.mem_erase.mp hx).1
  simp only [kloInvPhase,if_neg hn,id_eq,one_mul,←klo_trace_sign_add,add_comm x⁻¹ x]
  rfl

end

section

open scoped BigOperators

theorem carlitz_conic_exact {m : ℕ} (hm : 0 < m) [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    4*((kloTraceZeroConic m).card:ℤ) = (2:ℤ)^m-(-1:ℤ)^m+3*(-1:ℤ)^m*carlitzLucas m := by
  rw [galois_conic_character_identity (by omega),carlitz_trace_one hm,carlitz_kloosterman_eq hm]

end

section

open scoped BigOperators

theorem carlitz_small_conic_counts {m : ℕ} (hm : 0 < m) (hu : m ≤ 12) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] : (kloTraceZeroConic m).card=carlitzConicPrefix m := by
  have he : ∀ i : Fin 13, 0 < i.val → 4*(carlitzConicPrefix i.val:ℤ) =
      (2:ℤ)^i.val-(-1:ℤ)^i.val+3*(-1:ℤ)^i.val*carlitzLucas i.val := by decide +kernel
  have hh := he ⟨m,by omega⟩ hm
  have ht := carlitz_conic_exact hm
  change 4*(carlitzConicPrefix m:ℤ) = _ at hh
  omega

end

section

open scoped BigOperators

theorem carlitz_lucas_norm (m : ℕ) :
    carlitzLucas (m+1)^2+carlitzLucas (m+1)*carlitzLucas m+2*carlitzLucas m^2 = 7*(2:ℤ)^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    change (-carlitzLucas (m+1)-2*carlitzLucas m)^2+
      (-carlitzLucas (m+1)-2*carlitzLucas m)*carlitzLucas (m+1)+2*carlitzLucas (m+1)^2=_
    rw [pow_succ]
    nlinarith only [ih]

end

section

open scoped BigOperators

theorem carlitz_lucas_square_bound (m : ℕ) : carlitzLucas m^2 ≤ 4*(2:ℤ)^m := by
  nlinarith only [carlitz_lucas_norm m,sq_nonneg (2*carlitzLucas (m+1)+carlitzLucas m)]

end

section

open scoped BigOperators

theorem carlitz_ten_iff {m : ℕ} (hm : 0 < m) [Fintype (GaloisField 2 m)]
    [DecidableEq (GaloisField 2 m)] : 10 ≤ (kloTraceZeroConic m).card ↔ 7 ≤ m := by
  constructor
  · intro hh
    by_contra! h
    rw [carlitz_small_conic_counts hm (by omega)] at hh
    have hs : ∀ i : Fin 7, carlitzConicPrefix i.val < 10 := by decide +kernel
    exact (Nat.not_lt_of_ge hh) (hs ⟨m,by omega⟩)
  · intro h
    let q : ℤ := 2^m
    let k := carlitzLucas m
    have hq : (128:ℤ) ≤ q := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) h
    have hk : k^2 ≤ 4*q := carlitz_lucas_square_bound m
    have hqq : (5*k)^2 ≤ q^2 := by
      nlinarith only [hk,mul_nonneg (show 0 ≤ q by omega) (show 0 ≤ q-100 by omega)]
    have hk1 : -q ≤ 5*k := by
      by_contra! hx
      have ht := mul_pos (show 0 < -5*k-q by omega) (show 0 < -5*k+q by omega)
      nlinarith only [hqq,ht]
    have hk2 : 5*k ≤ q := by
      by_contra! hx
      have ht := mul_pos (show 0 < 5*k-q by omega) (show 0 < 5*k+q by omega)
      nlinarith only [hqq,ht]
    have he := carlitz_conic_exact hm
    have hs : (-1:ℤ)^m=1 ∨ (-1:ℤ)^m= -1 := by
      rcases Nat.even_or_odd m with hp|hp
      · exact Or.inl (hp.neg_one_pow)
      · exact Or.inr (hp.neg_one_pow)
    change 4*((kloTraceZeroConic m).card:ℤ)=q-(-1:ℤ)^m+3*(-1:ℤ)^m*k at he
    rcases hs with hs|hs <;> rw [hs] at he <;> omega

end

end MathFleet.W23.A401119
