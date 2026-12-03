import FourEndpoint
import Mathlib.Tactic.LinearCombination

namespace MO121687.Full
open MvPolynomial Finset

private def eTwo {R : Type*} [CommRing R] (a b c d : R) :=
  a*b+a*c+a*d+b*c+b*d+c*d

private def eThree {R : Type*} [CommRing R] (a b c d : R) :=
  a*b*c+a*b*d+a*c*d+b*c*d

private def rawFour {R : Type*} [CommRing R] (a b c d : R) :=
  2*(a*b*c*d)*eTwo a b c d +
  6*(a*b*c*d)*(a^2+b^2+c^2+d^2) +
  eTwo (a^2) (b^2) (c^2) (d^2)*eTwo a b c d +
  6*eThree (a^2) (b^2) (c^2) (d^2)

/-- Factor selected-subset contributions before expanding in the gaps. -/
private theorem mixture4_formula {σ : Type*} (a b c d : Poly σ) :
    mixture 4 [a,b,c,d] = C (1/96:ℚ)*rawFour a b c d := by
  have hsix : C (1/6:ℚ)*(6:Poly σ)=1 := by
    rw [show (6:Poly σ)=C (6:ℚ) by exact (C_eq_coe_nat 6).symm,←map_mul]
    norm_num
  have h16 : (C (1/16:ℚ):Poly σ)=C (1/96:ℚ)*6 := by
    rw [show (6:Poly σ)=C (6:ℚ) by exact (C_eq_coe_nat 6).symm,←map_mul]
    norm_num
  norm_num [mixture,profile,baseSlots,baseline,singletons,sum_range_succ,component,elem,
    Nat.choose,rawFour,eTwo,eThree]
  rw [h16]
  linear_combination (norm:=(unfold eTwo; ring)) C (1/96:ℚ)*
    ((a*b*c*d*eTwo a b c d)*2 + eTwo (a^2) (b^2) (c^2) (d^2)*eTwo a b c d)*hsix

/-- The positive homogeneous slices of the degree-six numerator. -/
private def fourNumerator {R : Type*} [CommSemiring R] (a b c d : R) : R :=
  a^4*b^2*1536 +
  a^4*b*(2048*c + 1024*d) +
  a^4*(2048*c^2 + 2048*c*d + 1536*d^2) +
  a^3*b^3*4224 +
  a^3*b^2*(8448*c + 4224*d) +
  a^3*b*(10240*c^2 + 10240*c*d + 6016*d^2) +
  a^3*(4096*c^3 + 6144*c^2*d + 5888*c*d^2 + 1920*d^3) +
  a^2*b^4*4176 +
  a^2*b^3*(11136*c + 5568*d) +
  a^2*b^2*(16896*c^2 + 16896*c*d + 8544*d^2) +
  a^2*b*(12288*c^3 + 18432*c^2*d + 15744*c*d^2 + 4800*d^3) +
  a^2*(3072*c^4 + 6144*c^3*d + 6912*c^2*d^2 + 3840*c*d^3 + 720*d^4) +
  a*b^5*1752 +
  a*b^4*(5840*c + 2920*d) +
  a*b^3*(10944*c^2 + 10944*c*d + 5104*d^2) +
  a*b^2*(11392*c^3 + 17088*c^2*d + 13536*c*d^2 + 3920*d^3) +
  a*b*(5632*c^4 + 11264*c^3*d + 11712*c^2*d^2 + 6080*c*d^3 + 1080*d^4) +
  a*(1024*c^5 + 2560*c^4*d + 3200*c^3*d^2 + 2240*c^2*d^3 + 720*c*d^4 + 72*d^5) +
  b^6*267 +
  b^5*(1068*c + 534*d) +
  b^4*(2420*c^2 + 2420*c*d + 1085*d^2) +
  b^3*(3232*c^3 + 4848*c^2*d + 3832*c*d^2 + 1108*d^3) +
  b^2*(2256*c^4 + 4512*c^3*d + 4728*c^2*d^2 + 2472*c*d^3 + 405*d^4) +
  b*(704*c^5 + 1760*c^4*d + 2272*c^3*d^2 + 1648*c^2*d^3 + 540*c*d^4 + 54*d^5) +
  (64*c^6 + 192*c^5*d + 336*c^4*d^2 + 352*c^3*d^3 + 180*c^2*d^4 + 36*c*d^5 + 3*d^6)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem fourNumerator_eq {R : Type*} [CommRing R] (a b c d : R) :
    3*(a+(a+b)+(a+b+c)+(a+b+c+d))^6-128*rawFour a (a+b) (a+b+c) (a+b+c+d) =
      fourNumerator a b c d := by
  unfold rawFour eTwo eThree fourNumerator
  ring

private theorem fourNumerator_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (a b c d : R) :
    φ (fourNumerator a b c d) = fourNumerator (φ a) (φ b) (φ c) (φ d) := by
  simp only [fourNumerator,map_add,map_mul,map_pow,map_ofNat]

private noncomputable def positiveSubsemiring (σ : Type*) : Subsemiring (Poly σ) where
  carrier := {p | Positive p}
  zero_mem' := Positive.zero
  one_mem' := Positive.one
  add_mem' := fun h k => h.add k
  mul_mem' := fun h k => h.mul k

private theorem fourNumerator_positive {σ : Type*} {a b c d : Poly σ}
    (ha : Positive a) (hb : Positive b) (hc : Positive c) (hd : Positive d) :
    Positive (fourNumerator a b c d) := by
  let a' : positiveSubsemiring σ := ⟨a,ha⟩
  let b' : positiveSubsemiring σ := ⟨b,hb⟩
  let c' : positiveSubsemiring σ := ⟨c,hc⟩
  let d' : positiveSubsemiring σ := ⟨d,hd⟩
  have h := (fourNumerator a' b' c' d').property
  change Positive ((positiveSubsemiring σ).subtype (fourNumerator a' b' c' d')) at h
  rw [fourNumerator_map] at h
  exact h

/-- All 84 coefficients of the full rounded four-input endpoint. -/
theorem four_endpoint : EndpointFour := by
  unfold EndpointFour fourList
  rw [below_iff]
  let a : Poly (Fin 4) := X 0
  let b : Poly (Fin 4) := X 1
  let c : Poly (Fin 4) := X 2
  let d : Poly (Fin 4) := X 3
  change Positive ((C (1/4:ℚ)*[a,a+b,a+b+c,a+b+c+d].sum)^6-
       mixture 4 [a,a+b,a+b+c,a+b+c+d])
  rw [mixture4_formula]
  simp only [List.sum_cons,List.sum_nil,add_zero,mul_pow,←map_pow]
  have h3 : (C ((1/4:ℚ)^6):Poly (Fin 4))=C (1/12288:ℚ)*3 := by
    rw [show (3:Poly (Fin 4))=C (3:ℚ) by exact (C_eq_coe_nat 3).symm,←map_mul]
    norm_num
  have h128 : (C (1/96:ℚ):Poly (Fin 4))=C (1/12288:ℚ)*128 := by
    rw [show (128:Poly (Fin 4))=C (128:ℚ) by exact (C_eq_coe_nat 128).symm,←map_mul]
    norm_num
  rw [h3,h128]
  convert (Positive.const (σ:=Fin 4) (show 0≤(1/12288:ℚ) by norm_num)).mul
      (fourNumerator_positive (a:=a) (b:=b) (c:=c) (d:=d)
        (Positive.var _) (Positive.var _) (Positive.var _) (Positive.var _)) using 1
  rw [←fourNumerator_eq]
  ring

end MO121687.Full

#print axioms MO121687.Full.four_endpoint
