import E39ConstantDeletion
import BinaryHeightCoordinates
import BinaryHeightCost
import RetainedPrimeCount
import FormalConjecturesForMathlib.Combinatorics.Basic

namespace DenseSidon.MixedRadix.ConstantOctave
open OctaveVolume (modulus modulus_spec mass volume volume_bounds volume_step prime_product coprime geometry)

open BinaryHeight (recode recode_iff radix radix_lower places places_pos places_mono half_word lower_word payload_valid capacity_product slots slots_le)
open LogCritical (width width_small width_cap)
theorem modulus_pos (j : ℕ) : 0<coords.q j := (modulus_spec j).1.pos

private theorem good_height {p : ℕ} (hp : eligible p) : 0<coords.height p := by
  change 0<height p
  have large:=height_large hp
  omega

private theorem reflect {a b c d : ℕ}
    (ha : eligible a) (hb : eligible b) (hc : eligible c) (hd : eligible d) :
    recode coords a+recode coords b=recode coords c+recode coords d ↔
    coords.word a+coords.word b=coords.word c+coords.word d :=
  recode_iff coords modulus_pos (valid ha) (valid hb)
    (valid hc) (valid hd)
    (good_height ha) (good_height hb) (good_height hc) (good_height hd)

private theorem injective {a b : ℕ} (ha : eligible a) (hb : eligible b)
    (eq : recode coords a=recode coords b) : a=b := by
  have old := (reflect ha ha hb hb).mp (by rw [eq])
  exact separates_labels ha hb (by omega)

noncomputable def capacity (k : ℕ) := places (radix coords.q) k

private theorem rad_pos (j : ℕ) : 0<radix coords.q j :=
  (show 0<2*coords.q j from Nat.mul_pos (by decide) (modulus_pos j)).trans_le (radix_lower _ _)

theorem capacity_pos (k : ℕ) : 0<capacity k := places_pos rad_pos k

theorem capacity_rises (k : ℕ) : capacity k<capacity (k+1) := by
  have q:=modulus_pos k
  have r:=radix_lower coords.q k
  change capacity k<capacity k*radix coords.q k
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<radix coords.q k by omega) (capacity_pos k)

private theorem bounded {p k : ℕ} (hp : eligible p) (hk : height p≤k) :
    recode coords p<capacity k := by
  have half:=half_word modulus_pos (payload_valid (valid hp))
  change 2*recode coords p<capacity (height p) at half
  have mono : capacity (height p)≤capacity k := places_mono rad_pos hk
  omega

private theorem positive {p : ℕ} (hp : eligible p) : 0<recode coords p := by
  have pos:=good_height hp
  obtain ⟨k,hk⟩ : ∃ k,coords.height p=k+1 := ⟨coords.height p-1,by omega⟩
  have hv:=payload_valid (valid hp)
  rw [hk] at hv
  have lower:=lower_word hv
  have low:=capacity_pos k
  unfold recode
  rw [hk]
  exact lt_of_lt_of_le low lower

noncomputable def sidonSet : Set ℕ := recode coords '' {p | coords.survives eligible p}

theorem sidonSet_sidon : IsSidon sidonSet := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩ eq
  have old := (reflect ha.1 hb.1 hc.1 hd.1).mp eq
  rcases coords.survivors_sidon eligible ha hb hc hd old with ⟨ac,bd⟩|⟨ad,bc⟩
  · exact Or.inl ⟨congrArg _ (separates_labels ha.1 hc.1 ac),
      congrArg _ (separates_labels hb.1 hd.1 bd)⟩
  · exact Or.inr ⟨congrArg _ (separates_labels ha.1 hd.1 ad),
      congrArg _ (separates_labels hb.1 hc.1 bc)⟩


set_option exponentiation.threshold 70000 in
theorem logarithmic_stage_count {k N : ℕ} (hk : 100000≤k) (lo : capacity k≤N) :
    2^(labelBits k-2) ≤ labelBits k * (Set.Icc 1 N ∩ sidonSet).ncard := by
  have count : Nat.primeCounting (2^(labelBits k-1)) ≤
      (Set.Icc 1 N ∩ sidonSet).ncard + (erased k).length + 2^70000 := by
    apply DenseSidon.PrimeCount.retained (erased k) 70000 (labelBits k) N
    · intro p prime large below keep
      have ok : eligible p := ⟨prime,large⟩
      have cap := below.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le (labelBits k) 1))
      have level := height_le cap
      refine ⟨⟨ok,fun bad => keep (erased_mem ok level bad)⟩,positive ok,(bounded ok level).le.trans lo⟩
    · intro p r hp hr eq
      exact injective hp.1 hr.1 eq
  have small := width_small k
  have supply := label_supply hk
  have bound := (Nat.le_succ k).trans (width_cap k)
  have twice := Nat.mul_le_mul bound bound
  rw [←Nat.pow_add] at twice
  exact DenseSidon.PrimeCount.after_deletion (w:=width k) (by omega)
    ((label_upper k).trans (by simpa only [two_mul] using twice))
    (erased_budget (by omega)) count

theorem sidonSet_infinite : sidonSet.Infinite := by
  intro finite
  let k := max 100000 (sidonSet.ncard+2)
  have huge : 100000≤k := le_max_left _ _
  have count : sidonSet.ncard+2≤k := le_max_right _ _
  have lower := logarithmic_stage_count (N:=capacity k) huge le_rfl
  have cap := Set.ncard_le_ncard (s:=Set.Icc 1 (capacity k) ∩ sidonSet)
    Set.inter_subset_right finite
  let L := labelBits k
  have contrary : 2^(L-2) ≤ L*sidonSet.ncard :=
    lower.trans (Nat.mul_le_mul_left _ cap)
  have large : 10*k+70010 ≤ L := label_supply huge
  have a : L ≤ 2^(2*width k) := by
    have step := Nat.mul_le_mul ((Nat.le_succ k).trans (width_cap k)) ((Nat.le_succ k).trans (width_cap k))
    rw [←Nat.pow_add] at step
    exact (label_upper k).trans (by simpa only [two_mul] using step)
  have b : sidonSet.ncard ≤ 2^(width k) := (show sidonSet.ncard ≤ k+1 by omega).trans (width_cap k)
  have bound := contrary.trans (Nat.mul_le_mul a b)
  rw [←Nat.pow_add] at bound
  have w := width_small k
  have exp : 2*width k+width k < L-2 := by omega
  exact (Nat.not_lt_of_ge bound) (Nat.pow_lt_pow_right (by decide : 1<2) exp)



theorem mass_positive (k : ℕ) : 0<mass k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih (modulus_spec k).1.pos

private theorem places_eq_mass (k : ℕ) : places coords.q k = mass k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change places coords.q k * modulus k = mass k * modulus k
    rw [ih]

theorem capacity_eq (k : ℕ) : capacity k=2^k*mass k*2^(slots k) := by
  unfold capacity
  rw [capacity_product,places_eq_mass]

theorem mass_le_capacity (k : ℕ) : mass k≤capacity k := by
  rw [capacity_eq]
  have a:=Nat.mul_le_mul_left (mass k) (show 1≤(2:ℕ)^k*2^(slots k) by positivity)
  simpa only [Nat.mul_one,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using a

theorem next_entropy_ceiling (k : ℕ) :
    capacity (k+1)<2^(volume k+2*k+4+LogCritical.width k) := by
  have step := (volume_step k).2
  have m : mass (k+1) < 2^(volume (k+1)+1) := Nat.lt_log2_self
  have t := Nat.mul_lt_mul_of_pos_left m (show 0<(2:ℕ)^(k+1) by positivity)
  rw [←Nat.pow_add] at t
  have pos : 0<(2:ℕ)^(slots (k+1)) := by positivity
  have high := Nat.mul_lt_mul_of_pos_right t pos
  rw [←Nat.pow_add] at high
  have w := slots_le (k+1)
  rw [capacity_eq]
  exact high.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by unfold LogCritical.width; omega))

end DenseSidon.MixedRadix.ConstantOctave

#print axioms DenseSidon.MixedRadix.ConstantOctave.sidonSet_sidon
#print axioms DenseSidon.MixedRadix.ConstantOctave.sidonSet_infinite
#print axioms DenseSidon.MixedRadix.ConstantOctave.logarithmic_stage_count
#print axioms DenseSidon.MixedRadix.ConstantOctave.next_entropy_ceiling
