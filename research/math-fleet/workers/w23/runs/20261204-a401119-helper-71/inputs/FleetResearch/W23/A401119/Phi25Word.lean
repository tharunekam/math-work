import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

def phi25Decode (w : ℕ) (i : Fin 20) : ZMod 2 := (w / 2^i.val : ℕ)

def phi25Shift (v : Fin 20 → ZMod 2) : Fin 20 → ZMod 2 :=
  ![v 19, v 0, v 1, v 2, v 3, v 4+v 19, v 5, v 6, v 7, v 8, v 9+v 19, v 10, v 11, v 12, v 13, v 14+v 19, v 15, v 16, v 17, v 18]

def phi25Horner (v : Fin 20 → ZMod 2) : List (ZMod 2) → (Fin 20 → ZMod 2)
  | [] => 0
  | a :: l => (fun i => a * v i) + phi25Shift (phi25Horner v l)

def phi25Mul (u v : Fin 20 → ZMod 2) : Fin 20 → ZMod 2 :=
  phi25Horner v [u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,u 9,u 10,u 11,u 12,u 13,u 14,u 15,u 16,u 17,u 18,u 19]

variable {K : Type*} [Field K]

def phi25Eval (ι : ZMod 2 →+* K) (z : K) (v : Fin 20 → ZMod 2) : K :=
  ι (v 0)+ι (v 1)*z+ι (v 2)*z^2+ι (v 3)*z^3+ι (v 4)*z^4+ι (v 5)*z^5+ι (v 6)*z^6+ι (v 7)*z^7+ι (v 8)*z^8+ι (v 9)*z^9+ι (v 10)*z^10+ι (v 11)*z^11+ι (v 12)*z^12+ι (v 13)*z^13+ι (v 14)*z^14+ι (v 15)*z^15+ι (v 16)*z^16+ι (v 17)*z^17+ι (v 18)*z^18+ι (v 19)*z^19

def phi25Scalar (ι : ZMod 2 →+* K) (z : K) : List (ZMod 2) → K
  | [] => 0
  | a :: l => ι a + z * phi25Scalar ι z l

def phi25WordVal (ι : ZMod 2 →+* K) (z : K) (w : ℕ) : K :=
  phi25Eval ι z (phi25Decode w)

theorem phi25_eval_add (ι : ZMod 2 →+* K) (z : K) (u v : Fin 20 → ZMod 2) :
    phi25Eval ι z (u + v) = phi25Eval ι z u + phi25Eval ι z v := by
  simp only [phi25Eval, Pi.add_apply, map_add]
  ring

theorem phi25_eval_scaled (ι : ZMod 2 →+* K) (z : K) (a : ZMod 2) (v : Fin 20 → ZMod 2) :
    phi25Eval ι z (fun i => a * v i) = ι a * phi25Eval ι z v := by
  simp only [phi25Eval, map_mul]
  ring

theorem phi25_eval_shift (ι : ZMod 2 →+* K) (z : K) (hz : z^20=1+z^5+z^10+z^15)
    (v : Fin 20 → ZMod 2) : phi25Eval ι z (phi25Shift v) = z * phi25Eval ι z v := by
  change ι (v 19)+ι (v 0)*z+ι (v 1)*z^2+ι (v 2)*z^3+ι (v 3)*z^4+ι (v 4+v 19)*z^5+ι (v 5)*z^6+ι (v 6)*z^7+ι (v 7)*z^8+ι (v 8)*z^9+ι (v 9+v 19)*z^10+ι (v 10)*z^11+ι (v 11)*z^12+ι (v 12)*z^13+ι (v 13)*z^14+ι (v 14+v 19)*z^15+ι (v 15)*z^16+ι (v 16)*z^17+ι (v 17)*z^18+ι (v 18)*z^19 = z * phi25Eval ι z v
  simp only [phi25Eval, map_add]
  linear_combination -(ι (v 19)) * hz

theorem phi25_eval_horner (ι : ZMod 2 →+* K) (z : K) (hz : z^20=1+z^5+z^10+z^15)
    (v : Fin 20 → ZMod 2) (l : List (ZMod 2)) :
    phi25Eval ι z (phi25Horner v l) = phi25Scalar ι z l * phi25Eval ι z v := by
  induction l with
  | nil => simp [phi25Horner, phi25Scalar, phi25Eval]
  | cons a l ih =>
    change phi25Eval ι z ((fun i => a * v i) + phi25Shift (phi25Horner v l)) =
      (ι a + z * phi25Scalar ι z l) * phi25Eval ι z v
    rw [phi25_eval_add, phi25_eval_scaled, phi25_eval_shift ι z hz, ih]
    ring

theorem phi25_eval_mul (ι : ZMod 2 →+* K) (z : K) (hz : z^20=1+z^5+z^10+z^15)
    (u v : Fin 20 → ZMod 2) :
    phi25Eval ι z (phi25Mul u v) = phi25Eval ι z u * phi25Eval ι z v := by
  unfold phi25Mul
  rw [phi25_eval_horner ι z hz]
  congr 1
  simp only [phi25Scalar, phi25Eval]
  ring

theorem phi25Word_one (ι : ZMod 2 →+* K) (z : K) : phi25WordVal ι z 1 = 1 := by
  change ι (1)+ι (0)*z+ι (0)*z^2+ι (0)*z^3+ι (0)*z^4+ι (0)*z^5+ι (0)*z^6+ι (0)*z^7+ι (0)*z^8+ι (0)*z^9+ι (0)*z^10+ι (0)*z^11+ι (0)*z^12+ι (0)*z^13+ι (0)*z^14+ι (0)*z^15+ι (0)*z^16+ι (0)*z^17+ι (0)*z^18+ι (0)*z^19 = 1
  simp

theorem phi25_add_words (ι : ZMod 2 →+* K) (z : K) (a b c : ℕ)
    (h : ∀ i : Fin 20, phi25Decode c i = (phi25Decode a + phi25Decode b) i) :
    phi25WordVal ι z a + phi25WordVal ι z b = phi25WordVal ι z c := by
  unfold phi25WordVal
  rw [← phi25_eval_add, ← funext h]

theorem phi25_mul_words (ι : ZMod 2 →+* K) (z : K) (hz : z^20=1+z^5+z^10+z^15) (a b c : ℕ)
    (h : ∀ i : Fin 20, phi25Decode c i = phi25Mul (phi25Decode a) (phi25Decode b) i) :
    phi25WordVal ι z a * phi25WordVal ι z b = phi25WordVal ι z c := by
  unfold phi25WordVal
  rw [← phi25_eval_mul ι z hz, ← funext h]

theorem phi25_ne_words [CharP K 2] (ι : ZMod 2 →+* K) (z : K) (hz : z^20=1+z^5+z^10+z^15)
    (a b c t : ℕ) (hc : ∀ i : Fin 20, phi25Decode c i = (phi25Decode a + phi25Decode b) i)
    (ht : ∀ i : Fin 20, phi25Decode 1 i = phi25Mul (phi25Decode c) (phi25Decode t) i) :
    phi25WordVal ι z a ≠ phi25WordVal ι z b := by
  intro he
  have h := phi25_add_words ι z a b c hc
  rw [he, CharTwo.add_self_eq_zero] at h
  have hm := phi25_mul_words ι z hz c t 1 ht
  rw [← h, zero_mul, phi25Word_one] at hm
  exact zero_ne_one hm

theorem phi25_pow_step (ι : ZMod 2 →+* K) (z : K) (hz : z^20=1+z^5+z^10+z^15)
    (u a b c p q : ℕ) (hp : (phi25WordVal ι z u)^p=phi25WordVal ι z a)
    (hq : (phi25WordVal ι z u)^q=phi25WordVal ι z b)
    (hm : ∀ i : Fin 20, phi25Decode c i = phi25Mul (phi25Decode a) (phi25Decode b) i) :
    (phi25WordVal ι z u)^(p+q)=phi25WordVal ι z c := by
  rw [pow_add, hp, hq]
  exact phi25_mul_words ι z hz a b c hm

end MathFleet.W23.A401119
