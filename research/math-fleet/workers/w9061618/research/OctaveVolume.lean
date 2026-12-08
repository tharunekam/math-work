import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Pairwise coprime prime coordinates attaining the one-bit height envelope. -/
namespace DenseSidon.MixedRadix.OctaveVolume

private theorem exists_modulus (j : ℕ) :
    ∃ q : ℕ, q.Prime ∧ 2^(j+1) < q ∧ q ≤ 2^(j+2) := by
  obtain ⟨q,hq,lower,upper⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(j+1)) (by positivity)
  refine ⟨q,hq,lower,?_⟩
  rw [show j+2=(j+1)+1 by omega,Nat.pow_succ,Nat.mul_comm (_^_) 2]
  exact upper

noncomputable def modulus (j : ℕ) : ℕ := Classical.choose (exists_modulus j)

theorem modulus_spec (j : ℕ) :
    (modulus j).Prime ∧ 2^(j+1) < modulus j ∧ modulus j ≤ 2^(j+2) :=
  Classical.choose_spec (exists_modulus j)

theorem coprime {i j : ℕ} (ij : i < j) : Nat.Coprime (modulus i) (modulus j) := by
  have lt : modulus i < modulus j := (modulus_spec i).2.2.trans_lt
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (show i+2 ≤ j+1 by omega)).trans_lt
      (modulus_spec j).2.1)
  exact (Nat.coprime_primes (modulus_spec i).1 (modulus_spec j).1).2 lt.ne

noncomputable def mass : ℕ → ℕ
  | 0 => 1
  | k+1 => mass k * modulus k

noncomputable def volume (k : ℕ) : ℕ := (mass k).log2

private theorem mass_pos (k : ℕ) : 0 < mass k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih (modulus_spec k).1.pos

theorem volume_step (k : ℕ) : volume k + (k+1) ≤ volume (k+1) ∧
    volume (k+1) ≤ volume k + (k+2) := by
  have floor : 2^(volume k) ≤ mass k := Nat.log2_self_le (mass_pos k).ne'
  have ceil : mass k < 2^(volume k+1) := Nat.lt_log2_self
  have lower : 2^(volume k+(k+1)) ≤ mass (k+1) := by
    rw [Nat.pow_add,mass]
    exact Nat.mul_le_mul floor (modulus_spec k).2.1.le
  have upper : mass (k+1) < 2^(volume k+(k+2)+1) := by
    rw [show volume k+(k+2)+1=(volume k+1)+(k+2) by omega,Nat.pow_add,mass]
    exact (Nat.mul_lt_mul_of_pos_right ceil (modulus_spec k).1.pos).trans_le
      (Nat.mul_le_mul_left _ (modulus_spec k).2.2)
  exact ⟨(Nat.le_log2 (mass_pos _).ne').mpr lower,
    Nat.le_of_lt_succ ((Nat.log2_lt (mass_pos _).ne').mpr upper)⟩

theorem volume_bounds (k : ℕ) :
    k*(k+1) ≤ 2*volume k ∧ 2*volume k ≤ k*(k+3) := by
  induction k with
  | zero => norm_num [volume,mass]
  | succ k ih =>
    obtain ⟨lo,hi⟩ := volume_step k
    change (k+1)*(k+1+1) ≤ 2*volume (k+1) ∧ 2*volume (k+1) ≤ (k+1)*(k+1+3)
    rw [show (k+1)*(k+1+1)=k*(k+1)+2*(k+1) by ring,
      show (k+1)*(k+1+3)=k*(k+3)+2*(k+2) by ring]
    omega

/-- At every height the one-bit envelope differs from the optimal leading
term by at most two bits, including rounding of the prime-product logarithm. -/
theorem pressure_window (k : ℕ) :
    let P := (volume (k+1):ℝ) - (volume k:ℝ) + (k:ℝ)
    let S := 2 * Real.sqrt 2 * Real.sqrt (volume k:ℝ)
    S-2 ≤ P ∧ P ≤ S+2 := by
  dsimp only
  have vlo : (k:ℝ)*((k:ℝ)+1) ≤ 2*(volume k:ℝ) := by exact_mod_cast (volume_bounds k).1
  have vhi : 2*(volume k:ℝ) ≤ (k:ℝ)*((k:ℝ)+3) := by exact_mod_cast (volume_bounds k).2
  have incLo : (volume k:ℝ)+((k:ℝ)+1) ≤ (volume (k+1):ℝ) := by exact_mod_cast (volume_step k).1
  have incHi : (volume (k+1):ℝ) ≤ (volume k:ℝ)+((k:ℝ)+2) := by exact_mod_cast (volume_step k).2
  let t := Real.sqrt (2*(volume k:ℝ))
  have tsq : t^2 = 2*(volume k:ℝ) := Real.sq_sqrt (by positivity)
  have tp : 0 ≤ t := Real.sqrt_nonneg _
  have kp : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have lower : (k:ℝ) ≤ t := by
    by_contra! e
    nlinarith only [mul_pos (sub_pos.mpr e) (show 0<(k:ℝ)+t by linarith only [e,tp]),tsq,vlo,kp]
  have upper : t ≤ (k:ℝ)+3/2 := by
    by_contra! e
    nlinarith only [mul_pos (sub_pos.mpr e) (show 0<t+((k:ℝ)+3/2) by linarith only [tp,kp]),tsq,vhi]
  have factor : 2 * Real.sqrt 2 * Real.sqrt (volume k:ℝ) = 2*t := by
    dsimp only [t]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    ring
  rw [factor]
  exact ⟨by linarith only [incLo,upper],by linarith only [incHi,lower]⟩

end DenseSidon.MixedRadix.OctaveVolume

#print axioms DenseSidon.MixedRadix.OctaveVolume.coprime
#print axioms DenseSidon.MixedRadix.OctaveVolume.volume_step
#print axioms DenseSidon.MixedRadix.OctaveVolume.volume_bounds
#print axioms DenseSidon.MixedRadix.OctaveVolume.pressure_window
