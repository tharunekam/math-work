import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem cubic_norm_factorization (t : ℕ) :
    2^(3*t)-1=(2^t-1)*(2^(2*t)+2^t+1) := by
  let q:ℕ:=2^t
  have hp : 0 < q:=by dsimp [q];positivity
  have he : 2^(3*t)=q^3 := by dsimp [q];rw [←pow_mul,Nat.mul_comm t _]
  have hf : 2^(2*t)=q^2 := by dsimp [q];rw [←pow_mul,Nat.mul_comm t _]
  rw [he,hf]
  change q^3-1=(q-1)*(q^2+q+1)
  obtain ⟨u,hu⟩ : ∃ u, q=u+1:=⟨q-1,by omega⟩
  rw [hu,Nat.add_sub_cancel]
  have h : (u+1)^3=u*((u+1)^2+(u+1)+1)+1:=by ring
  omega

end

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

end

section

open OMA.S_oeis_a401119

theorem differenceFiber_map_le {K L : Type*} [Field K] [Field L] [Finite L]
    (f : K →+* L) (d : ℕ) (a b : K) :
    (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard := by
  apply Set.ncard_le_ncard_of_injOn f
  · intro x hx
    change (f x + f a) ^ d + f x ^ d = f b
    have h : (x + a) ^ d + x ^ d = b := hx
    simpa only [map_add, map_pow] using congrArg f h
  · exact f.injective.injOn

theorem galoisField_subfield_embeds {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) :
    Nonempty (GaloisField 2 t →ₐ[ZMod 2] GaloisField 2 n) := by
  apply FiniteField.nonempty_algHom_of_finrank_dvd
  rw [GaloisField.finrank 2 ht, GaloisField.finrank 2 hn]
  exact hdiv

end

end MathFleet.W23.A401119
