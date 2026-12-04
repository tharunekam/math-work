import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.KloFourier
import Mathlib

/-! Exact fourth moment of binary Kloosterman sums, including frequency zero.
The denominator r*(r+1) has exactly the two equal-value indices r and r+1.
All sums are integer sums over the complete finite field. -/
namespace MathFleet.W23.A401119
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

def kloInvPhase (χ : K → ℤ) (x : K) : ℤ := if x=0 then 0 else χ x⁻¹

def binaryKloosterman [Fintype K] (χ : K → ℤ) (a : K) : ℤ :=
  kloSpectral χ id (kloInvPhase χ) a

def kloWeight (x : K) : ℤ := if x=0 ∨ x=1 then 0 else 1

def kloAux [Fintype K] (χ : K → ℤ) (b : K) : ℤ :=
  kloSpectral χ (fun r : K => (r*(r+1))⁻¹) kloWeight b

theorem klo_weight_card [Fintype K] : (∑ r : K, kloWeight r)=(Fintype.card K : ℤ)-2 := by
  have h (r : K) : kloWeight r=1-(if r=0 then (1:ℤ) else 0)-(if r=1 then (1:ℤ) else 0) := by
    by_cases h0 : r=0
    · subst r
      simp [kloWeight]
    by_cases h1 : r=1
    · subst r
      simp [kloWeight]
    simp [kloWeight,h0,h1]
  simp_rw [h,Finset.sum_sub_distrib]
  simp
  ring

theorem klo_weight_partner [CharP K 2] (x : K) : kloWeight (x+1)=kloWeight x := by
  have h0 : x+1=0 ↔ x=1 := CharTwo.add_eq_zero
  have h1 : x+1=1 ↔ x=0 := by
    constructor
    · intro h
      exact add_right_cancel (h.trans (zero_add (1:K)).symm)
    · rintro rfl
      exact zero_add _
  simp only [kloWeight,h0,h1,or_comm (x=1) (x=0)]

theorem klo_denominator_equal [CharP K 2] (u v : K) :
    (u*(u+1))⁻¹=(v*(v+1))⁻¹ ↔ v=u ∨ v=u+1 := by
  rw [inv_inj]
  constructor
  · intro h
    have hp : (v-u)*(v+u+1)=0 := by
      calc
        _=v*(v+1)-u*(u+1) := by ring
        _=0 := sub_eq_zero.mpr h.symm
    rcases mul_eq_zero.mp hp with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (CharTwo.add_eq_zero.mp (by simpa only [add_assoc] using h))
  · rintro (rfl | rfl)
    · rfl
    · rw [CharTwo.add_cancel_right,mul_comm]

theorem klo_inverse_derivative [CharP K 2] {x : K} (hx : x≠0) (h1 : x≠1) :
    (x+1)⁻¹+x⁻¹=(x*(x+1))⁻¹ := by
  have hp : x+1≠0 := fun h => h1 (CharTwo.add_eq_zero.mp h)
  have hn : x*(x+1)≠0 := mul_ne_zero hx hp
  have hm : ((x+1)⁻¹+x⁻¹)*(x*(x+1))=1 := by
    calc
      _=((x+1)⁻¹*(x+1))*x+(x⁻¹*x)*(x+1) := by ring
      _=x+(x+1) := by rw [inv_mul_cancel₀ hp,inv_mul_cancel₀ hx]; ring
      _=1 := by rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  calc
    _=(((x+1)⁻¹+x⁻¹)*(x*(x+1)))*(x*(x+1))⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hn,mul_one]
    _=_ := by rw [hm,one_mul]

theorem binary_kloosterman_at_one [Fintype K] (χ : K → ℤ)
    (ha : ∀ x y, χ (x+y)=χ x*χ y) :
    binaryKloosterman χ 1=(∑ x : K, if x=0 then 0 else χ (x+x⁻¹)) := by
  unfold binaryKloosterman kloSpectral
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x=0
  · simp only [kloInvPhase,if_pos hx,zero_mul]
  · simp only [kloInvPhase,if_neg hx,id_eq,one_mul,ha,mul_comm]

theorem klo_aux_zero [Fintype K] (χ : K → ℤ) (h0 : χ 0=1) :
    kloAux χ 0=(Fintype.card K:ℤ)-2 := by
  simpa only [kloAux,kloSpectral,zero_mul,h0,mul_one] using (klo_weight_card (K := K))

theorem klo_corr_zero [Fintype K] [CharP K 2] (χ : K → ℤ)
    (h0 : χ 0=1) (ha : ∀ x y, χ (x+y)=χ x*χ y) :
    kloCorrelation (kloInvPhase χ) 0=(Fintype.card K:ℤ)-1 := by
  have h (x : K) : kloInvPhase χ x * kloInvPhase χ (0+x)=1-(if x=0 then (1:ℤ) else 0) := by
    rw [zero_add]
    by_cases hx : x=0
    · simp [kloInvPhase,hx]
    · rw [kloInvPhase,if_neg hx,← pow_two,klo_sign_square h0 ha,if_neg hx,sub_zero]
  simp only [kloCorrelation,h,Finset.sum_sub_distrib]
  simp

theorem klo_corr_nonzero [Fintype K] [CharP K 2] (χ : K → ℤ)
    (ha : ∀ x y, χ (x+y)=χ x*χ y) {t : K} (ht : t≠0) :
    kloCorrelation (kloInvPhase χ) t=kloAux χ t⁻¹ := by
  calc
    _=∑ r : K, kloInvPhase χ (t*r)*kloInvPhase χ (t+t*r) :=
      ((Equiv.mulLeft₀ t ht).sum_comp (fun x : K => kloInvPhase χ x*kloInvPhase χ (t+x))).symm
    _=_ := by
      unfold kloAux kloSpectral
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r=0
      · subst r
        simp [kloInvPhase,kloWeight]
      by_cases h1 : r=1
      · subst r
        simp [kloInvPhase,kloWeight,CharTwo.add_self_eq_zero]
      have hp : r+1≠0 := fun h => h1 (CharTwo.add_eq_zero.mp h)
      have hnr : ¬(r=0 ∨ r=1) := not_or_intro hr h1
      rw [show t+t*r=t*(r+1) by ring,kloInvPhase,if_neg (mul_ne_zero ht hr),
        kloInvPhase,if_neg (mul_ne_zero ht hp),← ha,kloWeight,if_neg hnr,one_mul]
      apply congrArg χ
      calc
        _=t⁻¹*((r+1)⁻¹+r⁻¹) := by rw [mul_inv_rev,mul_inv_rev]; ring
        _=_ := by rw [klo_inverse_derivative hr h1]

theorem klo_aux_second [Fintype K] [CharP K 2] (χ : K → ℤ)
    (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (ho : ∀ t, (∑ a : K, χ (a*t))=if t=0 then (Fintype.card K : ℤ) else 0) :
    (∑ b : K, (kloAux χ b)^2)=(Fintype.card K : ℤ)*(2*((Fintype.card K:ℤ)-2)) := by
  unfold kloAux
  rw [klo_spectral_second_moment χ ha ho]
  congr 1
  calc
    _=∑ r : K, 2*kloWeight r := by
      apply Finset.sum_congr rfl
      intro r _
      have hn : r≠r+1 := by
        intro h
        have h0 : (0:K)=1 := add_left_cancel ((add_zero r).trans h)
        exact zero_ne_one h0
      have hsq : kloWeight r*kloWeight r=kloWeight r := by
        unfold kloWeight
        split_ifs <;> norm_num
      calc
        _=∑ s : K, ((if s=r then kloWeight r else 0)+(if s=r+1 then kloWeight r else 0)) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [klo_denominator_equal]
          by_cases h : s=r
          · subst s
            simp [hn,hsq]
          by_cases h' : s=r+1
          · subst s
            simp [Ne.symm hn,klo_weight_partner,hsq]
          simp [h,h']
        _=_ := by rw [Finset.sum_add_distrib]; simp; ring
    _=_ := by rw [←Finset.mul_sum,klo_weight_card]

theorem binary_kloosterman_fourth_moment [Fintype K] [CharP K 2] (χ : K → ℤ)
    (h0 : χ 0=1) (ha : ∀ x y, χ (x+y)=χ x*χ y)
    (ho : ∀ t, (∑ a : K, χ (a*t))=if t=0 then (Fintype.card K : ℤ) else 0) :
    (∑ a : K, (binaryKloosterman χ a)^4) =
      (Fintype.card K:ℤ)*(2*(Fintype.card K:ℤ)^2-2*(Fintype.card K:ℤ)-3) := by
  unfold binaryKloosterman
  rw [klo_fourier_fourth_as_correlation χ ha ho]
  have hp (t : K) : (kloCorrelation (kloInvPhase χ) t)^2=(kloAux χ t⁻¹)^2+
      if t=0 then ((Fintype.card K:ℤ)-1)^2-((Fintype.card K:ℤ)-2)^2 else 0 := by
    by_cases ht : t=0
    · subst t
      rw [klo_corr_zero χ h0 ha,inv_zero,klo_aux_zero χ h0,if_pos rfl]
      ring
    · rw [klo_corr_nonzero χ ha ht,if_neg ht,add_zero]
  simp_rw [hp,Finset.sum_add_distrib]
  rw [show (∑ t : K, (kloAux χ t⁻¹)^2)=(∑ t : K, (kloAux χ t)^2) from
    (Equiv.inv K).sum_comp (fun t : K => (kloAux χ t)^2),klo_aux_second χ ha ho]
  simp
  ring

end MathFleet.W23.A401119
