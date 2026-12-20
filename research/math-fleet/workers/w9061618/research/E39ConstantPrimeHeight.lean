import E39ConstantGeometry
import PrimeDigits

namespace DenseSidon.MixedRadix.ConstantOctave
open OctaveVolume (modulus modulus_spec mass volume volume_bounds volume_step prime_product coprime geometry)

open Critical (rate rate_bounds)
open LogCritical (width width_small)
noncomputable abbrev labelBits (k : ℕ) : ℕ := ConstantPenalty.labels volume k

theorem label_upper (k : ℕ) : labelBits k ≤ k*k := by
  apply Nat.floor_le_of_le
  have one : k ≤ k*k := by
    cases k with
    | zero => decide
    | succ k => simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k+1) (show 1≤k+1 by omega)
  have high : volume k ≤ 2*(k*k) := (geometry.upper k).trans (by omega)
  have vr : (volume k:ℝ) ≤ 2*((k:ℝ)*(k:ℝ)) := by exact_mod_cast high
  have penalty := mul_nonneg (show 0≤1/2-rate by linarith [rate_bounds.2]) (Nat.cast_nonneg (volume k) : (0:ℝ)≤_)
  push_cast
  nlinarith only [vr,penalty,show (0:ℝ)≤width k by positivity]

theorem label_supply {k : ℕ} (hk : 100000 ≤ k) :
    10*k+70010 ≤ labelBits k := by
  apply Nat.le_floor
  have kr : (100000:ℝ) ≤ k := by exact_mod_cast hk
  have lower : (k:ℝ)*(k:ℝ) ≤ 2*(volume k:ℝ) := by exact_mod_cast geometry.lower k
  have w : (width k:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast width_small k
  have positive := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1]) (Nat.cast_nonneg (volume k) : (0:ℝ)≤_)
  have tall := mul_nonneg (sub_nonneg.mpr kr) (Nat.cast_nonneg k : (0:ℝ)≤_)
  push_cast
  nlinarith only [kr,lower,w,positive,tall]

private theorem label_long {k : ℕ} (hk : 256 ≤ k) : k+2 ≤ labelBits k := by
  apply Nat.le_floor
  have kr : (256:ℝ) ≤ k := by exact_mod_cast hk
  have lower : (k:ℝ)*(k:ℝ) ≤ 2*(volume k:ℝ) := by exact_mod_cast geometry.lower k
  have w : (width k:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast width_small k
  have positive := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1]) (Nat.cast_nonneg (volume k) : (0:ℝ)≤_)
  have tall := mul_nonneg (sub_nonneg.mpr kr) (Nat.cast_nonneg k : (0:ℝ)≤_)
  push_cast
  nlinarith only [kr,lower,w,positive,tall]

private theorem admits_height (p : ℕ) : ∃ k, p ≤ 2^(labelBits k) := by
  let k := max 256 (p.log2+1)
  have step := label_long (k:=k) (le_max_left _ _)
  have large : p.log2+1 ≤ k := le_max_right _ _
  exact ⟨k,(Nat.le_of_lt Nat.lt_log2_self).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))⟩

noncomputable def height (p : ℕ) : ℕ := Nat.find (admits_height p)

theorem height_cap (p : ℕ) : p ≤ 2^(labelBits (height p)) := Nat.find_spec (admits_height p)

theorem height_le {p k : ℕ} (cut : p ≤ 2^(labelBits k)) : height p ≤ k :=
  Nat.find_min' (admits_height p) cut

theorem before_height {p j : ℕ} (small : j < height p) : 2^(labelBits j) < p := by
  by_contra! h
  have bound := height_le h
  omega

def eligible (p : ℕ) : Prop := p.Prime ∧ 2^70000 ≤ p

set_option exponentiation.threshold 70000 in
theorem height_large {p : ℕ} (hp : eligible p) : 257 ≤ height p := by
  by_contra! short
  have small : height p ≤ 256 := by omega
  have square := Nat.mul_le_mul small small
  have less : labelBits (height p) < 70000 := by have bound := label_upper (height p); omega
  have power := Nat.pow_lt_pow_right (by decide : 1<2) less
  exact (Nat.not_lt_of_ge (hp.2.trans (height_cap p))) power

set_option exponentiation.threshold 70000 in
private theorem modulus_lt {p j : ℕ} (hp : eligible p) (small : j < height p) : modulus j < p := by
  by_cases large : 256 ≤ j
  · exact (modulus_spec j).2.2.trans_lt ((Nat.pow_le_pow_right (by decide : 0<2) (label_long large)).trans_lt
      (before_height small))
  · exact (modulus_spec j).2.2.trans_lt ((Nat.pow_lt_pow_right (by decide : 1<2)
      (show j+2<70000 by omega)).trans_le hp.2)

private theorem read_digit {p j : ℕ} (hp : eligible p) (hj : j < height p) :
    ∃ e, modulus j < e ∧ e < 2*modulus j ∧
      p % modulus j = DenseSidon.PrimeDigits.base (modulus j)^e % modulus j := by
  apply (DenseSidon.PrimeDigits.base_spec (modulus_spec j).1).2
  intro zero
  have equal := (Nat.prime_dvd_prime_iff_eq (modulus_spec j).1 hp.1).mp (Nat.dvd_of_mod_eq_zero zero)
  exact (modulus_lt hp hj).ne equal

noncomputable def coords : Coordinates := by
  classical
  exact {q := modulus, g := fun j => DenseSidon.PrimeDigits.base (modulus j),
    height := height, digit := fun p j =>
      if h : eligible p ∧ j < height p then Classical.choose (read_digit h.1 h.2) else 0}

theorem valid {p : ℕ} (hp : eligible p) : coords.valid p := by
  classical
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    change j < height p at hj
    have data := Classical.choose_spec (read_digit hp hj)
    simpa [coords,hp,hj] using And.intro data.1 data.2.1
  · intro j hj
    change height p ≤ j at hj
    simp [coords,show ¬j < height p by omega]
  · intro j hj
    change j < height p at hj
    simpa [coords,hp,hj] using (Classical.choose_spec (read_digit hp hj)).2.2

theorem separates_labels {p r : ℕ} (pp : eligible p) (rr : eligible r)
    (eq : coords.word p=coords.word r) : p=r :=
  word_injective (F:=coords) rfl (valid pp) (valid rr) ((by decide : 256≤257).trans (height_large pp))
    ((by decide : 256≤257).trans (height_large rr)) (height_cap p) (height_cap r) eq

end DenseSidon.MixedRadix.ConstantOctave

#print axioms DenseSidon.MixedRadix.ConstantOctave.label_supply
#print axioms DenseSidon.MixedRadix.ConstantOctave.height_large
#print axioms DenseSidon.MixedRadix.ConstantOctave.valid
#print axioms DenseSidon.MixedRadix.ConstantOctave.separates_labels
