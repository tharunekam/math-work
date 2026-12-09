import BinaryHeightCoordinates
import BinaryHeightCost
import PrimeSurvivorCount

namespace DenseSidon.MixedRadix.BinaryHeight

open ActualVolume (coords height primeLabel mass volume labels)

theorem modulus_pos (j : ℕ) : 0<coords.q j := (primeModulus_spec j).1.pos

private theorem good_height {p : ℕ} (hp : primeLabel p) : 0<coords.height p := by
  change 0<height p
  have large:=ActualVolume.height_large hp.2
  omega

private theorem reflect {a b c d : ℕ}
    (ha : primeLabel a) (hb : primeLabel b) (hc : primeLabel c) (hd : primeLabel d) :
    recode coords a+recode coords b=recode coords c+recode coords d ↔
    coords.word a+coords.word b=coords.word c+coords.word d :=
  recode_iff coords modulus_pos (ActualVolume.valid ha) (ActualVolume.valid hb)
    (ActualVolume.valid hc) (ActualVolume.valid hd)
    (good_height ha) (good_height hb) (good_height hc) (good_height hd)

private theorem injective {a b : ℕ} (ha : primeLabel a) (hb : primeLabel b)
    (eq : recode coords a=recode coords b) : a=b := by
  have old := (reflect ha ha hb hb).mp (by rw [eq])
  exact ActualVolume.injective_words ha hb (by omega)

noncomputable def capacity (k : ℕ) := places (radix coords.q) k

private theorem rad_pos (j : ℕ) : 0<radix coords.q j :=
  (show 0<2*coords.q j from Nat.mul_pos (by decide) (modulus_pos j)).trans_le (radix_lower _ _)

theorem capacity_pos (k : ℕ) : 0<capacity k := places_pos rad_pos k

theorem capacity_rises (k : ℕ) : capacity k<capacity (k+1) := by
  have q:=modulus_pos k
  have r:=radix_lower coords.q k
  change capacity k<capacity k*radix coords.q k
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1<radix coords.q k by omega) (capacity_pos k)

private theorem bounded {p k : ℕ} (hp : primeLabel p) (hk : height p≤k) :
    recode coords p<capacity k := by
  have half:=half_word modulus_pos (payload_valid (ActualVolume.valid hp))
  change 2*recode coords p<capacity (height p) at half
  have mono : capacity (height p)≤capacity k := places_mono rad_pos hk
  omega

private theorem positive {p : ℕ} (hp : primeLabel p) : 0<recode coords p := by
  have pos:=good_height hp
  obtain ⟨k,hk⟩ : ∃ k,coords.height p=k+1 := ⟨coords.height p-1,by omega⟩
  have hv:=payload_valid (ActualVolume.valid hp)
  rw [hk] at hv
  have lower:=lower_word hv
  have low:=capacity_pos k
  unfold recode
  rw [hk]
  exact lt_of_lt_of_le low lower

noncomputable def survivorEncoding : SurvivorEncoding :=
  ⟨recode coords,capacity,positive,bounded,injective⟩

noncomputable def sidonSet : Set ℕ := survivorEncoding.values

theorem sidonSet_sidon : IsSidon sidonSet := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hc,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩ eq
  have old := (reflect ha.1 hb.1 hc.1 hd.1).mp eq
  rcases coords.survivors_sidon primeLabel ha hb hc hd old with ⟨ac,bd⟩|⟨ad,bc⟩
  · exact Or.inl ⟨congrArg _ (ActualVolume.injective_words ha.1 hc.1 ac),
      congrArg _ (ActualVolume.injective_words hb.1 hd.1 bd)⟩
  · exact Or.inr ⟨congrArg _ (ActualVolume.injective_words ha.1 hd.1 ad),
      congrArg _ (ActualVolume.injective_words hb.1 hc.1 bc)⟩

theorem sidonSet_infinite : sidonSet.Infinite := survivorEncoding.infinite

theorem logarithmic_stage_count {k N : ℕ} (hk : 100000≤k) (lo : capacity k≤N) :
    2^(labels k-2) ≤ labels k * (Set.Icc 1 N ∩ sidonSet).ncard :=
  survivorEncoding.logarithmic_stage_count hk lo

private theorem prime_product (k : ℕ) : places coords.q k=mass k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [places,ih,ActualVolume.mass_succ]
    exact Nat.mul_comm _ _

theorem capacity_eq (k : ℕ) : capacity k=2^k*mass k*2^(slots k) := by
  unfold capacity
  rw [capacity_product,prime_product]

theorem mass_le_capacity (k : ℕ) : mass k≤capacity k := by
  rw [capacity_eq]
  have a:=Nat.mul_le_mul_left (mass k) (show 1≤(2:ℕ)^k*2^(slots k) by positivity)
  simpa only [Nat.mul_one,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using a

theorem next_entropy_ceiling (k : ℕ) :
    capacity (k+1)<2^(volume k+3*k+4+LogCritical.width k) := by
  have step := (ActualVolume.volume_step k).2
  have m := (ActualVolume.volume_floor (k+1)).2
  have t := Nat.mul_lt_mul_of_pos_left m (show 0<(2:ℕ)^(k+1) by positivity)
  rw [←Nat.pow_add] at t
  have pos : 0<(2:ℕ)^(slots (k+1)) := by positivity
  have high := Nat.mul_lt_mul_of_pos_right t pos
  rw [←Nat.pow_add] at high
  have w := slots_le (k+1)
  rw [capacity_eq]
  exact high.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by unfold LogCritical.width; omega))

end DenseSidon.MixedRadix.BinaryHeight
#print axioms DenseSidon.MixedRadix.BinaryHeight.sidonSet_sidon
#print axioms DenseSidon.MixedRadix.BinaryHeight.sidonSet_infinite
#print axioms DenseSidon.MixedRadix.BinaryHeight.next_entropy_ceiling
