import Mathlib

namespace Erdos132.PentagonalLeaf
open scoped ComplexConjugate
set_option maxHeartbeats 0

theorem field_data {u : ℂ} (prim : IsPrimitiveRoot u 10) (small : ‖1-u^2‖^2<2) :
    u^4-u^3+u^2-u+1=0 ∧ conj u=u^9 ∧
    ∃t : ℝ, 1<t ∧ t<2 ∧ u+u^9=(t:ℂ) := by
  have order10:=prim.pow_eq_one
  have f : (u^5-1)*(u^5+1)=0 := by linear_combination order10
  have fifth : u^5+1=0:=(mul_eq_zero.mp f).resolve_left
    (sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide)))
  have nz : u+1≠0 := by
    intro h
    apply prim.pow_ne_one_of_pos_of_lt (k:=2) (by decide) (by decide)
    linear_combination (u-1)*h
  have rf : (u+1)*(u^4-u^3+u^2-u+1)=0 := by linear_combination fifth
  have relation:=(mul_eq_zero.mp rf).resolve_left nz
  have un:=Complex.norm_eq_one_of_pow_eq_one order10 (by decide:10≠0)
  have nu : u≠0:=by intro e;simp [e] at un
  have bar : conj u=u^9 := by
    rw [←Complex.inv_eq_conj un]
    apply mul_right_cancel₀ nu
    rw [inv_mul_cancel₀ nu,←pow_succ]
    exact order10.symm
  let t : ℝ:=2*u.re
  have trace : u+u^9=(t:ℂ) := by
    rw [←bar];apply Complex.ext <;> simp [t] <;> ring
  have cf : (u+u^9)^2-(u+u^9)-1=0 := by
    linear_combination ((-1:ℂ)+(-2:ℂ)*u^1+(1:ℂ)*u^3+(1:ℂ)*u^5+(2:ℂ)*u^6+(-1:ℂ)*u^8+(-1:ℂ)*u^9+(1:ℂ)*u^13+(1:ℂ)*u^14)*relation
  rw [trace] at cf
  have poly : t^2-t-1=0:=by exact_mod_cast cf
  have cd : (1-u^2)*conj (1-u^2)+(u+u^9)=3 := by
    simp only [map_sub,map_one,map_pow,bar]
    linear_combination ((-2:ℂ)+(-1:ℂ)*u^1+(-1:ℂ)*u^3+(2:ℂ)*u^5+(1:ℂ)*u^6+(1:ℂ)*u^8+(1:ℂ)*u^9+(-1:ℂ)*u^10+(-1:ℂ)*u^11+(-1:ℂ)*u^13+(-1:ℂ)*u^14+(1:ℂ)*u^15+(1:ℂ)*u^16)*relation
  rw [Complex.mul_conj',trace] at cd
  have val : ‖1-u^2‖^2+t=3:=by exact_mod_cast cd
  refine ⟨relation,bar,t,by linarith,?_,trace⟩
  nlinarith [sq_nonneg (t-2)]

private theorem real_gap {x y : ℂ} {t : ℝ} (h : 2*(x*conj x-y*conj y)=(t:ℂ)) :
    2*(‖x‖^2-‖y‖^2)=t := by
  rw [Complex.mul_conj',Complex.mul_conj'] at h
  exact_mod_cast h

theorem three_directions {u : ℂ} (prim : IsPrimitiveRoot u 10) (small : ‖1-u^2‖^2<2)
    (k : Fin 10) (first : ‖u^k.val-1‖^2≤‖1-u^2‖^2) (last : ‖u^k.val-u^2‖^2≤‖1-u^2‖^2) :
    k.val=0 ∨ k.val=1 ∨ k.val=2 := by
  obtain ⟨relation,bar,t,lo,hi,trace⟩:=field_data prim small
  fin_cases k
  · decide
  · decide
  · decide
  · have cert : 2*((u^3-1)*conj (u^3-1)-(1-u^2)*conj (1-u^2))=(-4:ℂ)+(4:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((4:ℂ)+(-2:ℂ)*u^2+(-2:ℂ)*u^4+(-4:ℂ)*u^5+(2:ℂ)*u^7+(-2:ℂ)*u^9+(-2:ℂ)*u^12+(2:ℂ)*u^14+(2:ℂ)*u^17+(2:ℂ)*u^18+(-2:ℂ)*u^20+(-2:ℂ)*u^21+(-2:ℂ)*u^22+(-2:ℂ)*u^23+(2:ℂ)*u^25+(2:ℂ)*u^26)*relation
    rw [trace] at cert
    have gap : 2*(‖u^3-1‖^2-‖1-u^2‖^2)=(-4:ℝ)+(4:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := first
    norm_num at cap
    norm_num at gap
    exfalso
    linarith
  · have cert : 2*((u^4-1)*conj (u^4-1)-(1-u^2)*conj (1-u^2))=(-2:ℂ)+(4:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((2:ℂ)+(-2:ℂ)*u^1+(-2:ℂ)*u^2+(2:ℂ)*u^3+(-2:ℂ)*u^4+(-4:ℂ)*u^5+(2:ℂ)*u^6+(2:ℂ)*u^7+(-2:ℂ)*u^8+(-2:ℂ)*u^9+(-2:ℂ)*u^11+(-2:ℂ)*u^12+(2:ℂ)*u^13+(2:ℂ)*u^14+(2:ℂ)*u^16+(2:ℂ)*u^17+(-2:ℂ)*u^20+(-4:ℂ)*u^21+(-2:ℂ)*u^22+(2:ℂ)*u^25+(4:ℂ)*u^26+(2:ℂ)*u^27+(-2:ℂ)*u^30+(-4:ℂ)*u^31+(-2:ℂ)*u^32+(2:ℂ)*u^35+(2:ℂ)*u^36)*relation
    rw [trace] at cert
    have gap : 2*(‖u^4-1‖^2-‖1-u^2‖^2)=(-2:ℝ)+(4:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := first
    norm_num at cap
    norm_num at gap
    exfalso
    linarith
  · have cert : 2*((u^5-1)*conj (u^5-1)-(1-u^2)*conj (1-u^2))=(2:ℂ)+(2:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((-2:ℂ)+(-4:ℂ)*u^1+(2:ℂ)*u^3+(2:ℂ)*u^6+(-2:ℂ)*u^8+(-2:ℂ)*u^9+(-2:ℂ)*u^10+(-2:ℂ)*u^11+(2:ℂ)*u^13+(2:ℂ)*u^14+(2:ℂ)*u^15+(2:ℂ)*u^16+(-4:ℂ)*u^20+(-4:ℂ)*u^21+(4:ℂ)*u^25+(4:ℂ)*u^26+(-4:ℂ)*u^30+(-4:ℂ)*u^31+(4:ℂ)*u^35+(4:ℂ)*u^36+(-4:ℂ)*u^40+(-4:ℂ)*u^41+(2:ℂ)*u^45+(2:ℂ)*u^46)*relation
    rw [trace] at cert
    have gap : 2*(‖u^5-1‖^2-‖1-u^2‖^2)=(2:ℝ)+(2:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := first
    norm_num at cap
    norm_num at gap
    exfalso
    linarith
  · have cert : 2*((u^6-1)*conj (u^6-1)-(1-u^2)*conj (1-u^2))=(-2:ℂ)+(4:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((2:ℂ)+(-2:ℂ)*u^1+(-2:ℂ)*u^2+(2:ℂ)*u^3+(-2:ℂ)*u^5+(-2:ℂ)*u^8+(-4:ℂ)*u^9+(-2:ℂ)*u^10+(2:ℂ)*u^13+(4:ℂ)*u^14+(2:ℂ)*u^15+(-2:ℂ)*u^19+(-4:ℂ)*u^20+(-2:ℂ)*u^21+(2:ℂ)*u^24+(4:ℂ)*u^25+(2:ℂ)*u^26+(-2:ℂ)*u^29+(-4:ℂ)*u^30+(-2:ℂ)*u^31+(2:ℂ)*u^34+(4:ℂ)*u^35+(2:ℂ)*u^36+(-2:ℂ)*u^39+(-4:ℂ)*u^40+(-2:ℂ)*u^41+(2:ℂ)*u^44+(4:ℂ)*u^45+(2:ℂ)*u^46+(-2:ℂ)*u^49+(-4:ℂ)*u^50+(-2:ℂ)*u^51+(2:ℂ)*u^55+(2:ℂ)*u^56)*relation
    rw [trace] at cert
    have gap : 2*(‖u^6-1‖^2-‖1-u^2‖^2)=(-2:ℝ)+(4:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := first
    norm_num at cap
    norm_num at gap
    exfalso
    linarith
  · have cert : 2*((u^7-1)*conj (u^7-1)-(1-u^2)*conj (1-u^2))=(-4:ℂ)+(4:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((4:ℂ)+(-2:ℂ)*u^2+(2:ℂ)*u^3+(-4:ℂ)*u^5+(-4:ℂ)*u^8+(-4:ℂ)*u^9+(4:ℂ)*u^13+(4:ℂ)*u^14+(-2:ℂ)*u^18+(-2:ℂ)*u^19+(-2:ℂ)*u^20+(-2:ℂ)*u^21+(2:ℂ)*u^23+(2:ℂ)*u^24+(2:ℂ)*u^25+(2:ℂ)*u^26+(-2:ℂ)*u^28+(-2:ℂ)*u^29+(-2:ℂ)*u^30+(-2:ℂ)*u^31+(2:ℂ)*u^33+(2:ℂ)*u^34+(2:ℂ)*u^35+(2:ℂ)*u^36+(-2:ℂ)*u^38+(-2:ℂ)*u^39+(-2:ℂ)*u^40+(-2:ℂ)*u^41+(2:ℂ)*u^43+(2:ℂ)*u^44+(2:ℂ)*u^45+(2:ℂ)*u^46+(-2:ℂ)*u^48+(-2:ℂ)*u^49+(-2:ℂ)*u^50+(-2:ℂ)*u^51+(2:ℂ)*u^53+(2:ℂ)*u^54+(2:ℂ)*u^55+(2:ℂ)*u^56+(-2:ℂ)*u^58+(-2:ℂ)*u^59+(-2:ℂ)*u^60+(-2:ℂ)*u^61+(2:ℂ)*u^65+(2:ℂ)*u^66)*relation
    rw [trace] at cert
    have gap : 2*(‖u^7-1‖^2-‖1-u^2‖^2)=(-4:ℝ)+(4:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := first
    norm_num at cap
    norm_num at gap
    exfalso
    linarith
  · have cert : 2*((u^8-u^2)*conj (u^8-u^2)-(1-u^2)*conj (1-u^2))=(-2:ℂ)+(4:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((-4:ℂ)*u^1+(-2:ℂ)*u^2+(2:ℂ)*u^3+(4:ℂ)*u^6+(2:ℂ)*u^7+(-2:ℂ)*u^8+(-4:ℂ)*u^9+(-4:ℂ)*u^10+(-4:ℂ)*u^11+(-2:ℂ)*u^12+(2:ℂ)*u^13+(4:ℂ)*u^14+(4:ℂ)*u^15+(4:ℂ)*u^16+(2:ℂ)*u^17+(-2:ℂ)*u^19+(-4:ℂ)*u^20+(-4:ℂ)*u^21+(-2:ℂ)*u^22+(2:ℂ)*u^24+(4:ℂ)*u^25+(2:ℂ)*u^26+(-2:ℂ)*u^29+(-4:ℂ)*u^30+(-2:ℂ)*u^31+(2:ℂ)*u^34+(4:ℂ)*u^35+(2:ℂ)*u^36+(-2:ℂ)*u^39+(-4:ℂ)*u^40+(-2:ℂ)*u^41+(2:ℂ)*u^44+(4:ℂ)*u^45+(2:ℂ)*u^46+(-2:ℂ)*u^49+(-4:ℂ)*u^50+(-2:ℂ)*u^51+(2:ℂ)*u^54+(4:ℂ)*u^55+(2:ℂ)*u^56+(-2:ℂ)*u^59+(-4:ℂ)*u^60+(-2:ℂ)*u^61+(2:ℂ)*u^64+(4:ℂ)*u^65+(2:ℂ)*u^66+(-2:ℂ)*u^69+(-4:ℂ)*u^70+(-2:ℂ)*u^71+(2:ℂ)*u^75+(2:ℂ)*u^76)*relation
    rw [trace] at cert
    have gap : 2*(‖u^8-u^2‖^2-‖1-u^2‖^2)=(-2:ℝ)+(4:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := last
    norm_num at cap
    norm_num at gap
    exfalso
    linarith
  · have cert : 2*((u^9-u^2)*conj (u^9-u^2)-(1-u^2)*conj (1-u^2))=(-4:ℂ)+(4:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((2:ℂ)+(-2:ℂ)*u^1+(-2:ℂ)*u^2+(2:ℂ)*u^3+(-2:ℂ)*u^5+(2:ℂ)*u^6+(2:ℂ)*u^7+(-2:ℂ)*u^8+(-4:ℂ)*u^9+(-2:ℂ)*u^10+(-2:ℂ)*u^11+(-2:ℂ)*u^12+(2:ℂ)*u^13+(4:ℂ)*u^14+(2:ℂ)*u^15+(2:ℂ)*u^16+(2:ℂ)*u^17+(-2:ℂ)*u^19+(-2:ℂ)*u^20+(-2:ℂ)*u^21+(-2:ℂ)*u^22+(2:ℂ)*u^24+(2:ℂ)*u^25+(2:ℂ)*u^26+(-2:ℂ)*u^28+(-2:ℂ)*u^29+(-2:ℂ)*u^30+(-2:ℂ)*u^31+(2:ℂ)*u^33+(2:ℂ)*u^34+(2:ℂ)*u^35+(2:ℂ)*u^36+(-2:ℂ)*u^38+(-2:ℂ)*u^39+(-2:ℂ)*u^40+(-2:ℂ)*u^41+(2:ℂ)*u^43+(2:ℂ)*u^44+(2:ℂ)*u^45+(2:ℂ)*u^46+(-2:ℂ)*u^48+(-2:ℂ)*u^49+(-2:ℂ)*u^50+(-2:ℂ)*u^51+(2:ℂ)*u^53+(2:ℂ)*u^54+(2:ℂ)*u^55+(2:ℂ)*u^56+(-2:ℂ)*u^58+(-2:ℂ)*u^59+(-2:ℂ)*u^60+(-2:ℂ)*u^61+(2:ℂ)*u^63+(2:ℂ)*u^64+(2:ℂ)*u^65+(2:ℂ)*u^66+(-2:ℂ)*u^68+(-2:ℂ)*u^69+(-2:ℂ)*u^70+(-2:ℂ)*u^71+(2:ℂ)*u^73+(2:ℂ)*u^74+(2:ℂ)*u^75+(2:ℂ)*u^76+(-2:ℂ)*u^78+(-2:ℂ)*u^79+(-2:ℂ)*u^80+(-2:ℂ)*u^81+(2:ℂ)*u^85+(2:ℂ)*u^86)*relation
    rw [trace] at cert
    have gap : 2*(‖u^9-u^2‖^2-‖1-u^2‖^2)=(-4:ℝ)+(4:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := last
    norm_num at cap
    norm_num at gap
    exfalso
    linarith

theorem leaf_step {u : ℂ} (prim : IsPrimitiveRoot u 10) (small : ‖1-u^2‖^2<2)
    (k : Fin 10) (origin : ‖u+u^k.val-0‖^2≤‖1-u^2‖^2)
    (first : ‖u+u^k.val-1‖^2≤‖1-u^2‖^2) (last : ‖u+u^k.val-u^2‖^2≤‖1-u^2‖^2) : k.val=6 := by
  obtain ⟨relation,bar,t,lo,hi,trace⟩:=field_data prim small
  fin_cases k
  · have cert : 2*(((u+u^0)-0)*conj ((u+u^0)-0)-(1-u^2)*conj (1-u^2))=(-2:ℂ)+(4:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((2:ℂ)+(2:ℂ)*u^3+(-2:ℂ)*u^5+(-2:ℂ)*u^8+(-2:ℂ)*u^9+(2:ℂ)*u^10+(2:ℂ)*u^11+(2:ℂ)*u^13+(2:ℂ)*u^14+(-2:ℂ)*u^15+(-2:ℂ)*u^16)*relation
    rw [trace] at cert
    have gap : 2*(‖(u+u^0)-0‖^2-‖1-u^2‖^2)=(-2:ℝ)+(4:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := origin
    norm_num at cap
    norm_num at gap
    exfalso
    linarith
  · have cert : 2*(((u+u^1)-0)*conj ((u+u^1)-0)-(1-u^2)*conj (1-u^2))=(2:ℂ)+(2:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((-4:ℂ)+(-6:ℂ)*u^1+(2:ℂ)*u^3+(4:ℂ)*u^5+(6:ℂ)*u^6+(-2:ℂ)*u^8+(-2:ℂ)*u^9+(2:ℂ)*u^10+(2:ℂ)*u^11+(2:ℂ)*u^13+(2:ℂ)*u^14+(-2:ℂ)*u^15+(-2:ℂ)*u^16)*relation
    rw [trace] at cert
    have gap : 2*(‖(u+u^1)-0‖^2-‖1-u^2‖^2)=(2:ℝ)+(2:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := origin
    norm_num at cap
    norm_num at gap
    exfalso
    linarith
  · have cert : 2*(((u+u^2)-0)*conj ((u+u^2)-0)-(1-u^2)*conj (1-u^2))=(-2:ℂ)+(4:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((-4:ℂ)*u^1+(-2:ℂ)*u^2+(2:ℂ)*u^3+(4:ℂ)*u^6+(2:ℂ)*u^7+(-2:ℂ)*u^8+(-4:ℂ)*u^9+(-2:ℂ)*u^10+(2:ℂ)*u^13+(4:ℂ)*u^14+(2:ℂ)*u^15)*relation
    rw [trace] at cert
    have gap : 2*(‖(u+u^2)-0‖^2-‖1-u^2‖^2)=(-2:ℝ)+(4:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := origin
    norm_num at cap
    norm_num at gap
    exfalso
    linarith
  · have cert : 2*(((u+u^3)-0)*conj ((u+u^3)-0)-(1-u^2)*conj (1-u^2))=(-4:ℂ)+(4:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((2:ℂ)+(-2:ℂ)*u^1+(-2:ℂ)*u^2+(2:ℂ)*u^3+(-2:ℂ)*u^5+(2:ℂ)*u^6+(2:ℂ)*u^7+(-2:ℂ)*u^8+(-4:ℂ)*u^9+(4:ℂ)*u^13+(4:ℂ)*u^14+(-2:ℂ)*u^18+(-2:ℂ)*u^19+(-2:ℂ)*u^20+(-2:ℂ)*u^21+(2:ℂ)*u^23+(2:ℂ)*u^24+(2:ℂ)*u^25+(2:ℂ)*u^26)*relation
    rw [trace] at cert
    have gap : 2*(‖(u+u^3)-0‖^2-‖1-u^2‖^2)=(-4:ℝ)+(4:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := origin
    norm_num at cap
    norm_num at gap
    exfalso
    linarith
  · have cert : 2*(((u+u^4)-1)*conj ((u+u^4)-1)-(1-u^2)*conj (1-u^2))=(2:ℂ)+(0:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((-2:ℂ)+(-4:ℂ)*u^1+(2:ℂ)*u^3+(-2:ℂ)*u^4+(4:ℂ)*u^6+(-2:ℂ)*u^8+(-2:ℂ)*u^11+(4:ℂ)*u^13+(2:ℂ)*u^14+(2:ℂ)*u^16+(-2:ℂ)*u^18+(-2:ℂ)*u^20+(-4:ℂ)*u^21+(2:ℂ)*u^23+(2:ℂ)*u^25+(4:ℂ)*u^26+(-2:ℂ)*u^28+(-2:ℂ)*u^30+(-4:ℂ)*u^31+(2:ℂ)*u^33+(2:ℂ)*u^35+(2:ℂ)*u^36)*relation
    rw [trace] at cert
    have gap : 2*(‖(u+u^4)-1‖^2-‖1-u^2‖^2)=(2:ℝ)+(0:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := first
    norm_num at cap
    norm_num at gap
    exfalso
    linarith
  · have cert : 2*(((u+u^5)-1)*conj ((u+u^5)-1)-(1-u^2)*conj (1-u^2))=(4:ℂ)+(-2:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((-4:ℂ)+(-4:ℂ)*u^1+(2:ℂ)*u^2+(2:ℂ)*u^3+(2:ℂ)*u^5+(2:ℂ)*u^6+(-2:ℂ)*u^7+(-2:ℂ)*u^8+(2:ℂ)*u^12+(2:ℂ)*u^13+(2:ℂ)*u^14+(2:ℂ)*u^15+(-2:ℂ)*u^17+(-4:ℂ)*u^20+(-2:ℂ)*u^21+(2:ℂ)*u^22+(4:ℂ)*u^25+(2:ℂ)*u^26+(-2:ℂ)*u^27+(-4:ℂ)*u^30+(-2:ℂ)*u^31+(2:ℂ)*u^32+(4:ℂ)*u^35+(2:ℂ)*u^36+(-2:ℂ)*u^37+(-4:ℂ)*u^40+(-2:ℂ)*u^41+(2:ℂ)*u^42+(2:ℂ)*u^45+(2:ℂ)*u^46)*relation
    rw [trace] at cert
    have gap : 2*(‖(u+u^5)-1‖^2-‖1-u^2‖^2)=(4:ℝ)+(-2:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := first
    norm_num at cap
    norm_num at gap
    exfalso
    linarith
  · rfl
  · have cert : 2*(((u+u^7)-u^2)*conj ((u+u^7)-u^2)-(1-u^2)*conj (1-u^2))=(4:ℂ)+(-2:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((-6:ℂ)+(-4:ℂ)*u^1+(4:ℂ)*u^2+(2:ℂ)*u^3+(6:ℂ)*u^5+(4:ℂ)*u^6+(-4:ℂ)*u^7+(-2:ℂ)*u^8+(2:ℂ)*u^9+(-2:ℂ)*u^10+(-4:ℂ)*u^11+(2:ℂ)*u^12+(2:ℂ)*u^13+(-2:ℂ)*u^14+(2:ℂ)*u^15+(6:ℂ)*u^16+(2:ℂ)*u^19+(-4:ℂ)*u^20+(-6:ℂ)*u^21+(-2:ℂ)*u^24+(2:ℂ)*u^25+(4:ℂ)*u^26+(2:ℂ)*u^29+(-2:ℂ)*u^30+(-4:ℂ)*u^31+(-2:ℂ)*u^34+(2:ℂ)*u^35+(4:ℂ)*u^36+(2:ℂ)*u^39+(-2:ℂ)*u^40+(-4:ℂ)*u^41+(-2:ℂ)*u^44+(2:ℂ)*u^45+(4:ℂ)*u^46+(2:ℂ)*u^49+(-2:ℂ)*u^50+(-4:ℂ)*u^51+(-2:ℂ)*u^54+(2:ℂ)*u^55+(4:ℂ)*u^56+(2:ℂ)*u^59+(-2:ℂ)*u^60+(-4:ℂ)*u^61+(2:ℂ)*u^65+(2:ℂ)*u^66)*relation
    rw [trace] at cert
    have gap : 2*(‖(u+u^7)-u^2‖^2-‖1-u^2‖^2)=(4:ℝ)+(-2:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := last
    norm_num at cap
    norm_num at gap
    exfalso
    linarith
  · have cert : 2*(((u+u^8)-u^2)*conj ((u+u^8)-u^2)-(1-u^2)*conj (1-u^2))=(2:ℂ)+(0:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((-4:ℂ)+(-4:ℂ)*u^1+(2:ℂ)*u^2+(2:ℂ)*u^3+(4:ℂ)*u^5+(4:ℂ)*u^6+(-2:ℂ)*u^7+(-2:ℂ)*u^8+(-2:ℂ)*u^10+(-4:ℂ)*u^11+(2:ℂ)*u^13+(2:ℂ)*u^15+(4:ℂ)*u^16+(2:ℂ)*u^17+(2:ℂ)*u^18+(-4:ℂ)*u^20+(-4:ℂ)*u^21+(-2:ℂ)*u^22+(-2:ℂ)*u^23+(4:ℂ)*u^25+(2:ℂ)*u^26+(2:ℂ)*u^28+(-4:ℂ)*u^30+(-2:ℂ)*u^31+(-2:ℂ)*u^33+(4:ℂ)*u^35+(2:ℂ)*u^36+(2:ℂ)*u^38+(-4:ℂ)*u^40+(-2:ℂ)*u^41+(-2:ℂ)*u^43+(4:ℂ)*u^45+(2:ℂ)*u^46+(2:ℂ)*u^48+(-4:ℂ)*u^50+(-2:ℂ)*u^51+(-2:ℂ)*u^53+(4:ℂ)*u^55+(2:ℂ)*u^56+(2:ℂ)*u^58+(-4:ℂ)*u^60+(-2:ℂ)*u^61+(-2:ℂ)*u^63+(4:ℂ)*u^65+(2:ℂ)*u^66+(2:ℂ)*u^68+(-4:ℂ)*u^70+(-2:ℂ)*u^71+(2:ℂ)*u^75+(2:ℂ)*u^76)*relation
    rw [trace] at cert
    have gap : 2*(‖(u+u^8)-u^2‖^2-‖1-u^2‖^2)=(2:ℝ)+(0:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := last
    norm_num at cap
    norm_num at gap
    exfalso
    linarith
  · have cert : 2*(((u+u^9)-0)*conj ((u+u^9)-0)-(1-u^2)*conj (1-u^2))=(-4:ℂ)+(4:ℂ)*(u+u^9) := by
      simp only [map_sub,map_add,map_zero,map_one,map_pow,bar]
      linear_combination ((2:ℂ)+(-2:ℂ)*u^1+(-2:ℂ)*u^2+(2:ℂ)*u^3+(-2:ℂ)*u^5+(2:ℂ)*u^6+(2:ℂ)*u^7+(-2:ℂ)*u^8+(-4:ℂ)*u^9+(-2:ℂ)*u^12+(2:ℂ)*u^13+(4:ℂ)*u^14+(2:ℂ)*u^17+(2:ℂ)*u^18+(-2:ℂ)*u^20+(-2:ℂ)*u^21+(-2:ℂ)*u^22+(-2:ℂ)*u^23+(2:ℂ)*u^25+(2:ℂ)*u^26+(2:ℂ)*u^27+(2:ℂ)*u^28+(-2:ℂ)*u^30+(-2:ℂ)*u^31+(-2:ℂ)*u^32+(-2:ℂ)*u^33+(2:ℂ)*u^35+(2:ℂ)*u^36+(2:ℂ)*u^37+(2:ℂ)*u^38+(-2:ℂ)*u^40+(-2:ℂ)*u^41+(-2:ℂ)*u^42+(-2:ℂ)*u^43+(2:ℂ)*u^45+(2:ℂ)*u^46+(2:ℂ)*u^47+(2:ℂ)*u^48+(-2:ℂ)*u^50+(-2:ℂ)*u^51+(-2:ℂ)*u^52+(-2:ℂ)*u^53+(2:ℂ)*u^55+(2:ℂ)*u^56+(2:ℂ)*u^57+(2:ℂ)*u^58+(-2:ℂ)*u^60+(-2:ℂ)*u^61+(-2:ℂ)*u^62+(-2:ℂ)*u^63+(2:ℂ)*u^65+(2:ℂ)*u^66+(2:ℂ)*u^67+(2:ℂ)*u^68+(-2:ℂ)*u^70+(-2:ℂ)*u^71+(-2:ℂ)*u^72+(-2:ℂ)*u^73+(2:ℂ)*u^75+(2:ℂ)*u^76+(2:ℂ)*u^77+(2:ℂ)*u^78+(-2:ℂ)*u^80+(-2:ℂ)*u^81+(2:ℂ)*u^85+(2:ℂ)*u^86)*relation
    rw [trace] at cert
    have gap : 2*(‖(u+u^9)-0‖^2-‖1-u^2‖^2)=(-4:ℝ)+(4:ℝ)*t := real_gap (by push_cast;exact cert)
    have cap := origin
    norm_num at cap
    norm_num at gap
    exfalso
    linarith

end Erdos132.PentagonalLeaf
#print axioms Erdos132.PentagonalLeaf.field_data
#print axioms Erdos132.PentagonalLeaf.three_directions
#print axioms Erdos132.PentagonalLeaf.leaf_step
