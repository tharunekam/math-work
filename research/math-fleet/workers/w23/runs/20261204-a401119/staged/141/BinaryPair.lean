import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.BinaryTrace
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K]

def fiberScalingEquiv (d : ℕ) (a b : K) (ha : a ≠ 0) :
    differenceFiber d (1 : K) b ≃ differenceFiber d a (a ^ d * b) where
  toFun x := by
    refine ⟨a * (x : K), ?_⟩
    change (a * (x : K) + a) ^ d + (a * (x : K)) ^ d = a ^ d * b
    rw [difference_scale]
    exact congrArg (fun z : K => a ^ d * z) x.property
  invFun y := by
    refine ⟨a⁻¹ * (y : K), ?_⟩
    change (a⁻¹ * (y : K) + 1) ^ d + (a⁻¹ * (y : K)) ^ d = b
    have hs := difference_scale d a (a⁻¹ * (y : K))
    have hc : a * (a⁻¹ * (y : K)) = (y : K) := by
      simp [ha]
    rw [hc] at hs
    have hy : ((y : K) + a) ^ d + (y : K) ^ d = a ^ d * b := y.property
    exact mul_left_cancel₀ (pow_ne_zero d ha) (hs.symm.trans hy)
  left_inv := by
    intro x
    apply Subtype.ext
    change a⁻¹ * (a * (x : K)) = (x : K)
    simp [ha]
  right_inv := by
    intro y
    apply Subtype.ext
    change a * (a⁻¹ * (y : K)) = (y : K)
    simp [ha]

theorem ncard_differenceFiber_scale (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a (a ^ d * b)).ncard =
      (differenceFiber d (1 : K) b).ncard := by
  exact (Set.ncard_congr' (fiberScalingEquiv d a b ha)).symm

theorem ncard_differenceFiber_normalize (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a b).ncard =
      (differenceFiber d (1 : K) ((a ^ d)⁻¹ * b)).ncard := by
  have h := ncard_differenceFiber_scale d a ((a ^ d)⁻¹ * b) ha
  have hc : a ^ d * ((a ^ d)⁻¹ * b) = b := by
    simp [pow_ne_zero d ha]
  rw [hc] at h
  exact h

theorem diffUnif_eq_normalized (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d =
      sSup {m : ℕ | ∃ b : GaloisField 2 n,
        m = Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = b}} := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨(a ^ d)⁻¹ * b, ncard_differenceFiber_normalize d a b ha⟩
  · rintro ⟨b, rfl⟩
    exact ⟨1, one_ne_zero, b, rfl⟩

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem as_frob_succ (x : K) (n : ℕ) : (x^(2^n))^2=x^(2^(n+1)) := by
  rw [←pow_mul,pow_succ 2 n]

theorem as_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

theorem asTraceSum_shift (n : ℕ) (x : K) :
    (asTraceSum n x)^2+x=asTraceSum (n+1) x := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    calc
      (asTraceSum (n+1) x)^2+x=
          ((asTraceSum n x)^2+x)+x^(2^(n+1)) := by
        rw [asTraceSum_succ,as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [ih,asTraceSum_succ (n+1)]

theorem asTraceSum_artinSchreier (n : ℕ) (x : K) :
    asTraceSum n (x^2+x)=x^(2^n)+x := by
  induction n with
  | zero => simp [asTraceSum,CharTwo.add_self_eq_zero]
  | succ n ih =>
    calc
      asTraceSum (n+1) (x^2+x)=((x^(2^n)+x)^2)+(x^2+x) := by
        rw [←asTraceSum_shift,ih]
      _ = (x^(2^(n+1))+(x^2+x^2))+x := by
        rw [as_square_add,as_frob_succ]
        ring
      _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

def asWeighted (a β : K) : ℕ → K
  | 0 => 0
  | n+1 => asWeighted a β n + asTraceSum n β * a^(2^n)

end

end MathFleet.W23.A401119
