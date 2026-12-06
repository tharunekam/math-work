import Degree26ChartData
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.FiveFamilyCount
import BaseThirteen
import FleetResearch.W23.A401119.Orbit

namespace MathFleet.W104.Degree26UpperCore
open MathFleet.W23.A401119 MathFleet.W104.Degree26Chart OMA.S_oeis_a401119
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem slot_standard (negativeKey_sound : ∀ i : ℕ, 6 ≤ diffUnif 26 (keyAt i))
    (d c : ℕ) (hd : d≠0) (hu : Nat.gcd d 67108863=1)
    (hf : diffUnif 26 d=4) (valid : check d c=true) :
    ∃ p ∈ positives, orbit 26 p=orbit 26 d := by
  have h : c%32<26 ∧ rotated d c≠0 ∧
      (rotated d c ∈ positives ∨ (keyAt (c/32)≠0 ∧
        (rotated d c=keyAt (c/32) ∨ rotated d c*keyAt (c/32)%67108863=1))) := by
    simpa [check,hu] using valid
  rcases h with ⟨hj,hr,hp | ⟨hk,he | he⟩⟩
  · refine ⟨rotated d c,hp,orbit_eq_of_mem (by decide) ?_⟩
    exact Finset.mem_image.mpr ⟨c%32,Finset.mem_range.mpr hj,rfl⟩
  · have hrot := diffUnif_shift_mod 26 d (c%32) (by decide) hd hr
    change diffUnif 26 (rotated d c)=diffUnif 26 d at hrot
    have hneg := negativeKey_sound (c/32)
    rw [he,hf] at hrot
    omega
  · have hrot := diffUnif_shift_mod 26 d (c%32) (by decide) hd hr
    change diffUnif 26 (rotated d c)=diffUnif 26 d at hrot
    have hinv := diffUnif_eq_of_mod_inverse 26 (rotated d c) (keyAt (c/32))
      (by decide) hr hk he
    have hneg := negativeKey_sound (c/32)
    rw [hf] at hrot
    omega

/-- The field and arithmetic consequences of normalizing onto a degree-13 representative. -/
def Normalization : Prop :=
  ∀ d ∈ Finset.Icc 1 67108862, Nat.gcd d 67108863=1 → diffUnif 26 d=4 →
    ∃ s ∈ MathFleet.W104.BaseThirteen.survivors, ∃ t<8193,
      0<s+8191*t ∧ Nat.gcd (s+8191*t) 67108863=1 ∧ diffUnif 26 (s+8191*t)=4 ∧
        orbit 26 (s+8191*t)=orbit 26 d

theorem upper_of_normalization (normalize : Normalization)
    (negativeKey_sound : ∀ i : ℕ, 6 ≤ diffUnif 26 (keyAt i))
    (coverage : ∀ s ∈ MathFleet.W104.BaseThirteen.survivors, ∀ t < 8193,
      ∃ c : ℕ, check (s+8191*t) c=true) : a 26≤25 := by
  classical
  let A := (Finset.Icc 1 (2^26-2)).filter (fun d => Nat.gcd d (2^26-1)=1 ∧ diffUnif 26 d=4)
  have hincl : A.image (orbit 26) ⊆ positives.toFinset.image (orbit 26) := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hi,hu,hf⟩ := Finset.mem_filter.mp hd
    obtain ⟨s,hs,t,ht,hpos,hunit,hfour,hsame⟩ := normalize d hi hu hf
    obtain ⟨c,hc⟩ := coverage s hs t ht
    obtain ⟨p,hp,horb⟩ := slot_standard negativeKey_sound _ c (Nat.ne_of_gt hpos) hunit hfour hc
    exact Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,horb.trans hsame⟩
  change (A.image (orbit 26)).card≤25
  calc
    _ ≤ (positives.toFinset.image (orbit 26)).card := Finset.card_le_card hincl
    _ ≤ positives.toFinset.card := Finset.card_image_le
    _ = 25 := by decide +kernel

/-- Conditional interface join; none of the three explicit hypotheses is an axiom.
    The final census must supply them with the compiled original field and chart proofs. -/
theorem exact_of_checked_interfaces (normalize : Normalization)
    (negativeKey_sound : ∀ i : ℕ, 6 ≤ diffUnif 26 (keyAt i))
    (coverage : ∀ s ∈ MathFleet.W104.BaseThirteen.survivors, ∀ t < 8193,
      ∃ c : ℕ, check (s+8191*t) c=true) : a 26=25 := by
  apply le_antisymm
  · exact upper_of_normalization normalize negativeKey_sound coverage
  · have lower := two_totient_add_one_le_a_of_mod_four (n:=26) (by decide) (by decide)
    rwa [show 2*Nat.totient (26/2)+1=25 by decide +kernel] at lower

#print axioms exact_of_checked_interfaces
#print axioms slot_standard
#print axioms upper_of_normalization
end MathFleet.W104.Degree26UpperCore
