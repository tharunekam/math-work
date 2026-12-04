import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.ConicPointCount
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

theorem galoisField_artinSchreier_iff_algebraTrace {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ Algebra.trace (ZMod 2) (GaloisField 2 n) a=0 := by
  rw [galoisField_artinSchreier_iff hn,←algebraMap_trace_eq_asTraceSum hn]
  constructor
  · intro h
    apply (algebraMap (ZMod 2) (GaloisField 2 n)).injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]

end

section

open OMA.S_oeis_a401119

theorem galoisField_subfield_embeds {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) :
    Nonempty (GaloisField 2 t →ₐ[ZMod 2] GaloisField 2 n) := by
  apply FiniteField.nonempty_algHom_of_finrank_dvd
  rw [GaloisField.finrank 2 ht, GaloisField.finrank 2 hn]
  exact hdiv

end

section

variable {K : Type*} [Field K] [CharP K 2]

def normEightCenter (z : K) : K := z^2+z

def normEightCubic (u : K) : K := 1+u+u^3

def normEightDelta (Q : K →+* K) (x : K) : K :=
  (x+1)^8*(x+1)*Q (x+1)+x^8*x*Q x

def normEightShifts (h k : K) : Fin 4 → K := ![0,h,k,h+k]

theorem norm_eight_square_add (x y : K) : (x+y)^2=x^2+y^2 := by
  change (x+y)^(2^1)=x^(2^1)+y^(2^1)
  rw [add_pow_char_pow]

theorem norm_eight_center_add (x y : K) :
    normEightCenter (x+y)=normEightCenter x+normEightCenter y := by
  simp only [normEightCenter,norm_eight_square_add]
  ring

theorem norm_eight_center_add_one (x : K) : normEightCenter (x+1)=normEightCenter x := by
  rw [norm_eight_center_add]
  simp [normEightCenter,CharTwo.add_self_eq_zero]

theorem norm_eight_centers_injective {h k : K} (hh : normEightCenter h≠0)
    (hk : normEightCenter k≠0) (hne : normEightCenter h≠normEightCenter k) :
    Function.Injective (fun i => normEightCenter (normEightShifts h k i)) := by
  let u:=normEightCenter h
  let v:=normEightCenter k
  change u≠0 at hh
  change v≠0 at hk
  change u≠v at hne
  have hv : u+v≠0 := fun e => hne (CharTwo.add_eq_zero.mp e)
  have hu1 : u+v≠u := fun e => hk (add_left_cancel (show u+v=u+0 by simpa using e))
  have hv1 : u+v≠v := fun e => hh (add_right_cancel (show u+v=0+v by simpa using e))
  have hf (i : Fin 4) : normEightCenter (normEightShifts h k i)=![0,u,v,u+v] i := by
    fin_cases i
    · change (0:K)^2+0=0
      simp
    · rfl
    · rfl
    · exact norm_eight_center_add h k
  intro i j e
  rw [hf,hf] at e
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hh,Ne.symm hk,Ne.symm hne,Ne.symm hv,
    Ne.symm hu1,Ne.symm hv1]

def normEightLinear (T h : K) : K := (T+1)*h^8+h^2+T*h

theorem norm_eight_add_pow (x y : K) : (x+y)^8=x^8+y^8 := by
  change (x+y)^(2^3)=x^(2^3)+y^(2^3)
  rw [add_pow_char_pow]

theorem norm_eight_linear_add (T h k : K) :
    normEightLinear T (h+k)=normEightLinear T h+normEightLinear T k := by
  simp only [normEightLinear,norm_eight_add_pow,norm_eight_square_add]
  ring

end

end MathFleet.W23.A401119
