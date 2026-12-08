import SparseHeightWords
import ActualModulusDensity

namespace DenseSidon.MixedRadix.HeightTags

open ActualVolume (coords height primeLabel mass volume labels)

def places (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => r 0 * places (fun j => r (j+1)) k

theorem places_succ (r : ℕ → ℕ) (k : ℕ) : places r (k+1)=places r k*r k := by
  induction k generalizing r with
  | zero => simp [places]
  | succ k ih =>
    change r 0 * places (fun j => r (j+1)) (k+1) =
      (r 0 * places (fun j => r (j+1)) k) * r (k+1)
    rw [ih, Nat.mul_assoc]

theorem encode_lt_places (r f : ℕ → ℕ) (k : ℕ) (hf : ∀ j, f j<r j) :
    encode r f k<places r k := by
  induction k generalizing r f with
  | zero => decide
  | succ k ih =>
    have lower := ih (fun j => r (j+1)) (fun j => f (j+1)) (fun j => hf (j+1))
    have inc := Nat.mul_le_mul_left (r 0) (Nat.succ_le_of_lt lower)
    rw [Nat.mul_succ] at inc
    change f 0+r 0*encode (fun j => r (j+1)) (fun j => f (j+1)) k <
      r 0*places (fun j => r (j+1)) k
    have z := hf 0
    omega

def countSlots : ℕ → ℕ
  | 0 => 0
  | k+1 => countSlots k + if marker k then 1 else 0

theorem countSlots_le (k : ℕ) : countSlots k≤k.log2+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [countSlots]
    by_cases m : marker k
    · rw [if_pos m]
      by_cases z : k=0
      · subst k; decide
      · have jump : k.log2<(k+1).log2 := (Nat.log2_lt z).mpr (by
          change 2^(k+1).log2=k+1 at m
          omega)
        omega
    · rw [if_neg m]
      by_cases z : k=0
      · subst k; decide
      · have weak : k.log2≤(k+1).log2 := (Nat.le_log2 (by omega : k+1≠0)).mpr
          ((Nat.log2_self_le z).trans (Nat.le_succ k))
        omega

noncomputable def capacity (k : ℕ) := places (radixAt coords) k

theorem capacity_eq (k : ℕ) : capacity k=2^k*27^(countSlots k)*mass k := by
  induction k with
  | zero => simp [capacity,places,countSlots,ActualVolume.mass,moduli]
  | succ k ih =>
    have step : capacity (k+1)=capacity k*radixAt coords k := places_succ _ _
    rw [step,ih,ActualVolume.mass_succ,countSlots]
    by_cases m : marker k
    · simp only [radixAt,radix,if_pos m,Nat.pow_succ]
      change _=2^k*2*(27^(countSlots k)*27)*(coords.q k*mass k)
      ring
    · simp only [radixAt,radix,if_neg m,Nat.add_zero,Nat.mul_one,Nat.pow_succ]
      change _=2^k*2*27^(countSlots k)*(coords.q k*mass k)
      ring

theorem capacity_upper (k : ℕ) : capacity k≤2^(k+6*countSlots k)*mass k := by
  rw [capacity_eq,Nat.pow_add,Nat.pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

theorem mass_le_capacity (k : ℕ) : mass k≤capacity k := by
  rw [capacity_eq]
  simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (mass k)
    (show 1≤(2:ℕ)^k*27^(countSlots k) by positivity))

theorem capacity_pos (k : ℕ) : 0<capacity k := (ActualVolume.mass_pos k).trans_le (mass_le_capacity k)

theorem next_capacity_product (k : ℕ) :
    capacity (k+1) < 2^(volume k+3*k+4)*27^((k+1).log2+1) := by
  have step := (ActualVolume.volume_step k).2
  have m := (ActualVolume.volume_floor (k+1)).2
  have t := Nat.mul_lt_mul_of_pos_left m (show 0<(2:ℕ)^(k+1) by positivity)
  rw [←Nat.pow_add] at t
  have e : (k+1)+(volume (k+1)+1)≤volume k+3*k+4 := by omega
  have low := t.trans_le (Nat.pow_le_pow_right (by decide : 0<2) e)
  have high := Nat.pow_le_pow_right (by decide : 0<27) (countSlots_le (k+1))
  rw [capacity_eq,show 2^(k+1)*27^countSlots (k+1)*mass (k+1)=
      (2^(k+1)*mass (k+1))*27^countSlots (k+1) by ring]
  exact (Nat.mul_lt_mul_of_pos_right low (by positivity)).trans_le (Nat.mul_le_mul_left _ high)

theorem capacity_rises (k : ℕ) : capacity k<capacity (k+1) := by
  have q : 1<coords.q k := (primeModulus_spec k).1.one_lt
  have r : 1<radixAt coords k := by
    unfold radixAt radix
    split <;> omega
  have step := places_succ (radixAt coords) k
  change capacity (k+1)=capacity k*radixAt coords k at step
  rw [step]
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left r (capacity_pos k)

theorem tagged_below {p k : ℕ} (hp : primeLabel p) (h : height p≤k) : word coords p<capacity k := by
  have hv := ActualVolume.valid hp
  have small (j : ℕ) : packed coords p j<radixAt coords j := by
    have lo := payload_lt (j:=j) hv (primeModulus_spec j).1.pos
    have pair := packed_pair_lt lo lo (height p) (height p) j
    change packed coords p j+packed coords p j<radixAt coords j at pair
    omega
  rw [←word_padding hv h]
  exact encode_lt_places _ _ k small

theorem tagged_positive {p : ℕ} (hp : primeLabel p) : 0<word coords p := by
  have high := ActualVolume.height_large hp.2
  have first := (ActualVolume.valid hp).1.1 0 (show 0<height p by omega)
  have pos : 0<packed coords p 0 := by unfold packed digit payload; omega
  obtain ⟨k,hk⟩ : ∃ k, coords.height p=k+1 :=
    ⟨height p-1,by change height p=height p-1+1; omega⟩
  simp only [word,hk,encode]
  omega

theorem entropy_ceiling (k : ℕ) :
    capacity k<2^(volume k+k+6*(k.log2+1)+1) := by
  have m := (ActualVolume.volume_floor k).2
  apply (capacity_upper k).trans_lt
  have h := Nat.mul_lt_mul_of_pos_left m (show 0<(2:ℕ)^(k+6*countSlots k) by positivity)
  rw [←Nat.pow_add] at h
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by have z:=countSlots_le k; omega))

theorem next_entropy_ceiling (k : ℕ) :
    capacity (k+1)<2^(volume k+3*k+6*((k+1).log2+1)+4) := by
  have step := (ActualVolume.volume_step k).2
  exact (entropy_ceiling (k+1)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

end DenseSidon.MixedRadix.HeightTags

#print axioms DenseSidon.MixedRadix.HeightTags.tagged_below
#print axioms DenseSidon.MixedRadix.HeightTags.next_entropy_ceiling
