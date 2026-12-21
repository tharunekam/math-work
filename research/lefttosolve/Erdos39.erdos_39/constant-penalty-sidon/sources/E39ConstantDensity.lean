import E39ConstantSidonSet
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt

namespace DenseSidon.MixedRadix.ConstantOctave
open OctaveVolume (modulus modulus_spec mass volume volume_bounds volume_step prime_product coprime geometry)

open BinaryHeight (slots slots_le)
open Critical (rate rate_bounds)
open LogCritical (width)

theorem capacity_window {N s : Nat} (hn : capacity s ≤ N) :
    ∃ k, s ≤ k ∧ capacity k ≤ N ∧ N < capacity (k+1) := by
  have loop (m : Nat) : ∃ k, s ≤ k ∧ capacity k ≤ capacity s + m ∧
      capacity s + m < capacity (k+1) := by
    induction m with
    | zero => exact ⟨s,Nat.le_refl _,Nat.le_refl _,capacity_rises s⟩
    | succ m ih =>
      obtain ⟨k,hk,hlo,hhi⟩ := ih
      by_cases h : capacity s + (m+1) < capacity (k+1)
      · exact ⟨k,hk,by omega,h⟩
      · have q := capacity_rises (k+1)
        exact ⟨k+1,by omega,by omega,by omega⟩
  have id : capacity s + (N-capacity s) = N := by omega
  simpa [id] using loop (N-capacity s)



theorem octave_stage {k N : ℕ} (hk : 100000≤k) (lo : capacity k≤N) (hi : N≤capacity (k+1)) :
    (N:ℝ)^rate ≤ ((labelBits k:ℝ)*((Set.Icc 1 N ∩ sidonSet).ncard:ℝ)) *
      (2:ℝ)^((rate)*(width k:ℝ)+2*rate*(k:ℝ)+4*rate+5) := by
  let e:=volume k+2*k+4+width k
  have natcap : N≤2^e := hi.trans (next_entropy_ceiling k).le
  have cap : (N:ℝ)≤(2:ℝ)^e := by exact_mod_cast natcap
  have rc : 0≤rate := by linarith [rate_bounds.1]
  have bound:=Real.rpow_le_rpow (Nat.cast_nonneg N) cap rc
  rw [←Real.rpow_natCast 2 e,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)] at bound
  have count:=logarithmic_stage_count hk lo
  have low : (2:ℝ)^(labelBits k-2)≤(labelBits k:ℝ)*((Set.Icc 1 N ∩ sidonSet).ncard:ℝ) := by
    exact_mod_cast count
  have floor : rate*(volume k:ℝ)-2<(labelBits k:ℝ)+1 := Nat.lt_floor_add_one _
  have large:=label_supply hk
  have shift : ((labelBits k-2:ℕ):ℝ)=(labelBits k:ℝ)-2 := by
    rw [Nat.cast_sub (by omega : 2≤labelBits k),Nat.cast_ofNat]
  have exponent : (e:ℝ)*rate≤((labelBits k-2:ℕ):ℝ)+
      ((rate)*(width k:ℝ)+2*rate*(k:ℝ)+4*rate+5) := by
    rw [shift]
    dsimp [e]
    push_cast
    nlinarith only [floor]
  have upper:=bound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) exponent)
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast] at upper
  exact upper.trans (mul_le_mul_of_nonneg_right low (Real.rpow_nonneg (by norm_num) _))

theorem octave_all_cutoffs {N : ℕ} (hn : capacity 100000≤N) :
    let R:=(2*N.log2).sqrt
    (N:ℝ)^rate ≤ ((N.log2:ℝ)*((Set.Icc 1 N ∩ sidonSet).ncard:ℝ)) *
      ((2*((R:ℝ)+1))^(rate) * (2:ℝ)^(2*rate*(R:ℝ)+4*rate+5)) := by
  let R:=(2*N.log2).sqrt
  obtain ⟨k,hk,lo,hi⟩:=capacity_window hn
  have npos:=(capacity_pos k).trans_le lo
  have pos := mass_positive k
  have power : 2^(volume k)≤N := (Nat.log2_self_le pos.ne').trans ((mass_le_capacity k).trans lo)
  have logBound := (Nat.le_log2 npos.ne').mpr power
  have kBound : k≤R := Nat.le_sqrt.mpr ((geometry.lower k).trans (Nat.mul_le_mul_left 2 logBound))
  have lBound : (labelBits k:ℝ)≤N.log2 := by
    have hl := ConstantPenalty.twice_labels_le geometry (show 256≤k by omega)
    exact_mod_cast (show labelBits k≤N.log2 by omega)
  have carry : (2:ℕ)^(width k)≤2*(R+1) := by
    have lower:=(Nat.log2_self_le (Nat.succ_ne_zero k)).trans (Nat.add_le_add_right kBound 1)
    rw [width,Nat.pow_succ,Nat.mul_comm 2 (R+1)]
    exact Nat.mul_le_mul_right 2 lower
  have realCarry : (2:ℝ)^(width k)≤2*((R:ℝ)+1) := by exact_mod_cast carry
  have nonneg : (0:ℝ)≤rate := by linarith [rate_bounds.1]
  have poly : (2:ℝ)^((rate)*(width k:ℝ))≤(2*((R:ℝ)+1))^(rate) := by
    rw [mul_comm (rate),Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) realCarry nonneg
  have pred : 2*rate*(k:ℝ)+4*rate+5≤2*rate*(R:ℝ)+4*rate+5 := by
    have z : (k:ℝ)≤R := by exact_mod_cast kBound
    linarith only [mul_le_mul_of_nonneg_left z (show 0≤2*rate by linarith [rate_bounds.1])]
  have stage:=octave_stage hk lo hi.le
  rw [show (rate)*(width k:ℝ)+2*rate*(k:ℝ)+4*rate+5 =
    (rate)*(width k:ℝ)+(2*rate*(k:ℝ)+4*rate+5) by ring,
    Real.rpow_add (by norm_num : (0:ℝ)<2)] at stage
  exact stage.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right lBound (Nat.cast_nonneg _))
    (mul_le_mul poly (Real.rpow_le_rpow_of_exponent_le (by norm_num) pred)
      (Real.rpow_nonneg (by norm_num) _) (by positivity))
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

theorem octave_quantitative_sidon : ∃ A : Set ℕ,A.Infinite ∧ IsSidon A ∧
    ∀ N : ℕ,stageCutoff 100000≤N →
      (N:ℝ)^rate≤((N.log2:ℝ)*((Set.Icc 1 N ∩ A).ncard:ℝ)) *
      ((2*(((2*N.log2).sqrt:ℝ)+1))^(rate) * (2:ℝ)^(2*rate*((2*N.log2).sqrt:ℝ)+4*rate+5)) := by
  have window (k : ℕ) (large : 4≤k) : capacity k ≤ stageCutoff k := by
    have slotsBound := slots_le k
    have loglt : k.log2 < k := (Nat.log2_lt (by omega : k≠0)).mpr Nat.lt_two_pow_self
    have b : mass k < 2^(volume k+1) := Nat.lt_log2_self
    have hi := Nat.mul_lt_mul_of_pos_left b (show 0<(2:ℕ)^k by positivity)
    rw [←Nat.pow_add] at hi
    have all := Nat.mul_lt_mul_of_pos_right hi (show 0<(2:ℕ)^(slots k) by positivity)
    rw [←Nat.pow_add] at all
    rw [capacity_eq]
    apply all.le.trans
    unfold stageCutoff
    apply Nat.pow_le_pow_right (by decide : 0<2)
    have vh := (volume_bounds k).2
    rw [show k*(k+3)=k*k+3*k by ring] at vh
    have sq := Nat.mul_le_mul_right k (show 3≤k by omega)
    omega
  exact ⟨sidonSet,sidonSet_infinite,sidonSet_sidon,fun _ h =>
    octave_all_cutoffs ((window 100000 (by decide)).trans h)⟩

end DenseSidon.MixedRadix.ConstantOctave
#print axioms DenseSidon.MixedRadix.ConstantOctave.octave_stage
#print axioms DenseSidon.MixedRadix.ConstantOctave.octave_quantitative_sidon
