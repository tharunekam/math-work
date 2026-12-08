import Mathlib

namespace E138Regularity.Straightening
open Finset

/-- Three terminal lifts and two possible positive lifts in each of the
two preceding cyclic windows multiply the rectification cap by four. -/
theorem double_ancestor_clip_count {W blocks : ℕ} (terminal : 3*blocks≤6*W+6) :
    3*2*2*blocks≤24*(W+1) := by omega

/-- If a clipped interval shorter than T is discarded, its entire absolute
correlation costs at most T. The aggregate cost over a complete terminal
grid is at most ε times the actual terminal prime volume. -/
theorem short_signed_cell_mass {p N : ℕ} (pos : 0<N) {T ε : ℝ} (tp : 0≤T) (ep : 0≤ε)
    (small : 48*T≤ε*(Nat.sqrt N:ℝ)) {I : Type*}
    (active : Fin (p/N) → Finset I) (length : Fin (p/N) → I → ℕ)
    (count : ∀ a, (active a).card≤24*(Nat.sqrt N+1)) :
    (∑ a : Fin (p/N), ∑ i ∈ active a,
      if (length a i:ℝ)<T then (length a i:ℝ) else 0)≤ε*(p:ℝ) := by
  classical
  let W := Nat.sqrt N
  have wp : 1≤W := Nat.sqrt_pos.mpr pos
  have square : W*W≤N := Nat.sqrt_le _
  have wnd : (W:ℝ)+1≤2*(W:ℝ) := by
    have h : (1:ℝ)≤W := by exact_mod_cast wp
    linarith
  have wreal : (W:ℝ)*(W:ℝ)≤(N:ℝ) := by exact_mod_cast square
  have perSize : (24:ℝ)*((W:ℝ)+1)*T≤ε*(N:ℝ) := calc
    _ ≤ 24*(2*(W:ℝ))*T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wnd (by norm_num)) tp
    _ = (W:ℝ)*(48*T) := by ring
    _ ≤ (W:ℝ)*(ε*(W:ℝ)) := mul_le_mul_of_nonneg_left small (by positivity)
    _ = ε*((W:ℝ)*(W:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left wreal ep
  have one (a : Fin (p/N)) :
      (∑ i ∈ active a, if (length a i:ℝ)<T then (length a i:ℝ) else 0)≤ε*(N:ℝ) := calc
    _ ≤ ∑ _i ∈ active a, T := sum_le_sum (fun i _ => by
      by_cases h : (length a i:ℝ)<T
      · simpa only [if_pos h] using h.le
      · simpa only [if_neg h] using tp)
    _ = ((active a).card:ℝ)*T := by simp
    _ ≤ 24*((W:ℝ)+1)*T := mul_le_mul_of_nonneg_right (by exact_mod_cast count a) tp
    _ ≤ _ := perSize
  have grid : ((p/N:ℕ):ℝ)*(N:ℝ)≤(p:ℝ) := by exact_mod_cast Nat.div_mul_le_self p N
  calc
    _ ≤ ∑ _a : Fin (p/N), ε*(N:ℝ) := sum_le_sum (fun a _ => one a)
    _ = ((p/N:ℕ):ℝ)*(ε*(N:ℝ)) := by simp
    _ = ε*(((p/N:ℕ):ℝ)*(N:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left grid ep

/-- The complete genuine nested tree has combined terminal prime volume at
most 16p. Sum the losses with the same global epsilon and retain the original
host as the scale even when widths and terminal primes depend on the leaf. -/
theorem sum_short_signed_losses {A : Type*} [Fintype A] (p : ℕ) (size : A → ℕ)
    (loss : A → ℝ) {ε : ℝ} (ep : 0≤ε) (cap : (∑ a, size a)≤16*p)
    (each : ∀ a, loss a≤ε*(size a:ℝ)) : (∑ a, loss a)≤16*ε*(p:ℝ) := by
  classical
  have castCap : (∑ a, (size a:ℝ))≤16*(p:ℝ) := by exact_mod_cast cap
  calc
    _ ≤ ∑ a, ε*(size a:ℝ) := sum_le_sum (fun a _ => each a)
    _ = ε*∑ a, (size a:ℝ) := (mul_sum _ _ _).symm
    _ ≤ ε*(16*(p:ℝ)) := mul_le_mul_of_nonneg_left castCap ep
    _ = _ := by ring

end E138Regularity.Straightening
