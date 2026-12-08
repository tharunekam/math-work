import Mathlib

/-! Reciprocal form of the shifted-divisor obstruction in the registered exceptional case.
A choice of k produces a factorization of 5*k*p+1. It detects a witness without enumerating
the original shifts a. These statements apply to all positive k and all integer parameters. -/

namespace SierpinskiShift

def Shift (p : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p+a ∧ 5*a ∣ d+1

def Reciprocal (p : ℕ) : Prop :=
  ∃ k d : ℕ, 0 < k ∧ 0 < d ∧ d ∣ 5*k*p+1 ∧ 5*k ∣ d+1

theorem reciprocal_iff (p : ℕ) : Shift p ↔ Reciprocal p := by
  constructor
  · rintro ⟨a,d,ha,hd,hdiv,k,hk⟩
    have hkp : 0 < k := by
      by_contra! h
      rw [show k=0 by omega,Nat.mul_zero] at hk
      omega
    refine ⟨k,d,hkp,hd,?_,a,?_⟩
    · apply (Nat.dvd_add_iff_left (dvd_refl d)).mpr
      have he : 5*k*p+1+d = 5*k*(p+a) := by
        calc
          5*k*p+1+d = 5*k*p+(d+1) := by omega
          _ = 5*k*(p+a) := by rw [hk]; ring
      rw [he]
      exact dvd_mul_of_dvd_right hdiv _
    · rw [hk]
      ring
  · rintro ⟨k,d,hk,hd,hprod,a,ha⟩
    have hap : 0 < a := by
      by_contra! h
      rw [show a=0 by omega,Nat.mul_zero] at ha
      omega
    refine ⟨a,d,hap,hd,?_,k,?_⟩
    · have hc : d.Coprime (d+1) :=
        (Nat.coprime_self_add_right).mpr (by simp)
      have hkdiv : 5*k ∣ d+1 := ⟨a,ha⟩
      have hc' := hc.of_dvd_right hkdiv
      apply hc'.dvd_of_dvd_mul_left
      have he : 5*k*(p+a) = (5*k*p+1)+d := by
        calc
          5*k*(p+a) = 5*k*p+(5*k*a) := by ring
          _ = (5*k*p+1)+d := by rw [← ha]; omega
      rw [he]
      exact Nat.dvd_add hprod (dvd_refl d)
    · rw [ha]
      ring

/-- In the progression p=M*n+1, the constant factor 5*k+1 yields all lower-degree
prime-factor screens simultaneously whenever it divides M. Neither u nor v must be prime. -/
theorem of_normalized_factors {M k t n u v : ℕ} (hk : 0 < k)
    (hM : M=(5*k+1)*t) (hu : u ∣ 5*k+1) (hv : v ∣ 5*k*t*n+1)
    (hres : 5*k ∣ u*v+1) : Shift (M*n+1) := by
  apply (reciprocal_iff _).mpr
  have hup : 0 < u := Nat.pos_of_dvd_of_pos hu (by omega)
  have hvp : 0 < v := Nat.pos_of_dvd_of_pos hv (by omega)
  refine ⟨k,u*v,hk,Nat.mul_pos hup hvp,?_,hres⟩
  have he : 5*k*(M*n+1)+1 = (5*k+1)*(5*k*t*n+1) := by rw [hM]; ring
  rw [he]
  exact Nat.mul_dvd_mul hu hv

/-- Reciprocal parameters furnished by the registered progression p=278460*n+1. -/
def parameters : List (ℕ × ℕ) := [(1,46410), (4,13260), (5,10710), (7,7735), (10,5460), (18,3060), (25,2210), (31,1785), (44,1260), (61,910), (95,585), (109,510), (214,260), (265,210), (655,85), (928,60), (1591,35), (5569,10)]

theorem parameters_sound : ∀ row ∈ parameters, (5*row.1+1)*row.2=278460 := by
  intro row h
  have all : parameters.all (fun e => decide ((5*e.1+1)*e.2=278460)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all row h)

end SierpinskiShift
