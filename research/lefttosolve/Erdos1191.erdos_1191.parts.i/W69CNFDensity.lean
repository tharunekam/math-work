import W69CNF
import W69Polylog

/-! # Erdős 1191(i) for every Sidon set recognized by a padded CNF grammar -/

namespace W69CNF

open Filter Topology

/-- Recognition with leading zeros identifies the length-n value set with
the positive members of A below b^n. For any such finite CNF grammar, the
entire normalized count converges to zero. -/
theorem critical_tendsto_of_padded_grammar {V : Type*} [Fintype V] {b : ℕ}
    (hb : 2 ≤ b) (G : Grammar V b) (A : Set ℕ) (hs : IsSidon A)
    (recognizes : ∀ n, values G n = A ∩ Set.Icc 1 (b^n-1)) :
    Tendsto (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ Set.Icc 1 x).ncard / (x : ℝ) ^ (1/2 : ℝ) *
        Real.log x ^ (1/2 : ℝ))) atTop (𝓝 0) := by
  let q := Fintype.card V
  let K := 1+q*b+q^3
  let L := Real.log (b : ℝ)
  have hbpos : 0 < b := by omega
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  apply W69Polylog.critical_tendsto_of_log_bound A ((K : ℝ)*(2/L)^3) 3
  filter_upwards [eventually_ge_atTop (b^2)] with x hx
  let t := Nat.log b x
  have ht : 2 ≤ t := Nat.le_log_of_pow_le (by omega) hx
  have x_pos : 0 < x := (by positivity : 0 < b^2).trans_le hx
  have hlo : b^t ≤ x := Nat.pow_log_le_self _ x_pos.ne'
  have hhi : x < b^(t+1) := Nat.lt_pow_succ_log_self (by omega) _
  have sub : A ∩ Set.Icc 1 x ⊆ values G (t+1) := by
    rw [recognizes]
    intro a ha
    exact ⟨ha.1,ha.2.1,ha.2.2.trans (by omega)⟩
  have sid : IsSidon (values G (t+1)) := by
    rw [recognizes]
    exact Set.IsSidon.subset hs Set.inter_subset_left
  obtain ⟨hf, hcard⟩ := cardinal_bound G (t+1) sid
  have one : 1 ≤ (t+2)^3 := Nat.succ_le_of_lt (by positivity)
  have lin : t+2 ≤ (t+2)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t+2)
      (by decide : 1 ≤ 3)
  have ht3 : (A ∩ Set.Icc 1 x).ncard ≤ K*(t+2)^3 := by
    refine (Set.ncard_le_ncard sub hf).trans (hcard.trans ?_)
    change 1+q*b*(t+2)+q^3*(t+2)^3 ≤ (1+q*b+q^3)*(t+2)^3
    nlinarith only [one,Nat.mul_le_mul_left (q*b) lin]
  have hloR : (b : ℝ)^t ≤ (x : ℝ) := by exact_mod_cast hlo
  have hl := Real.log_le_log (by positivity : 0 < (b : ℝ)^t) hloR
  rw [Real.log_pow] at hl
  have htR : (t : ℝ)+2 ≤ (2/L)*Real.log x := by
    have h : (t : ℝ)+2 ≤ 2*t := by exact_mod_cast (by omega : t+2 ≤ 2*t)
    calc
      (t : ℝ)+2 ≤ 2*(t : ℝ) := h
      _ ≤ 2*Real.log x/L := (le_div_iff₀ hL).mpr (by dsimp [L]; linarith)
      _ = _ := by ring
  have hxlog : 0 ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  calc
    _ ≤ (K : ℝ)*((t : ℝ)+2)^3 := by exact_mod_cast ht3
    _ ≤ (K : ℝ)*((2/L)*Real.log x)^3 := by gcongr
    _ = _ := by norm_num [mul_pow] <;> ring

end W69CNF
