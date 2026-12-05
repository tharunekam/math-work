import Degree26NegativeIndex
import Degree26Chart
import BaseThirteen
import FleetResearch.W23.A401119.Orbit
namespace MathFleet.W104.Degree26Upper
open MathFleet.W23.A401119 MathFleet.W104.Degree26Chart MathFleet.W104.Degree26 OMA.S_oeis_a401119
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem slot_standard (d c : ℕ) (hd : d≠0) (hu : Nat.gcd d 67108863=1)
    (hf : diffUnif 26 d=4) (valid : check d c=true) :
    ∃ p ∈ positives, orbit 26 p=orbit 26 d := by
  by_cases hz : c=0
  · simp [check,hz,hu] at valid
  · simp only [check,if_neg hz,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at valid
    rcases valid with ⟨hj,hr,⟨_,hp⟩ | ⟨hk,⟨_,he⟩ | ⟨_,he⟩⟩⟩
    · refine ⟨rotated d c,hp,orbit_eq_of_mem (by decide) ?_⟩
      exact Finset.mem_image.mpr ⟨shift c,Finset.mem_range.mpr hj,rfl⟩
    · have hrot := diffUnif_shift_mod 26 d (shift c) (by decide) hd hr
      change diffUnif 26 (rotated d c)=diffUnif 26 d at hrot
      have hneg := negativeKey_sound (c/128)
      rw [he,hf] at hrot
      omega
    · have hrot := diffUnif_shift_mod 26 d (shift c) (by decide) hd hr
      change diffUnif 26 (rotated d c)=diffUnif 26 d at hrot
      have hinv := diffUnif_eq_of_mod_inverse 26 (rotated d c) (keyAt (c/128))
        (by decide) hr hk he
      have hneg := negativeKey_sound (c/128)
      rw [hf] at hrot
      omega

def Normalization : Prop :=
  ∀ d ∈ Finset.Icc 1 67108862, Nat.gcd d 67108863=1 → diffUnif 26 d=4 →
    ∃ s ∈ MathFleet.W104.BaseThirteen.survivors, ∃ t<8193,
      0<s+8191*t ∧ Nat.gcd (s+8191*t) 67108863=1 ∧ diffUnif 26 (s+8191*t)=4 ∧
        orbit 26 (s+8191*t)=orbit 26 d

theorem upper_of_normalization (normalize : Normalization) : a 26≤25 := by
  classical
  let A := (Finset.Icc 1 (2^26-2)).filter (fun d => Nat.gcd d (2^26-1)=1 ∧ diffUnif 26 d=4)
  have hincl : A.image (orbit 26) ⊆ positives.toFinset.image (orbit 26) := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hi,hu,hf⟩ := Finset.mem_filter.mp hd
    obtain ⟨s,hs,t,ht,hpos,hunit,hfour,hsame⟩ := normalize d hi hu hf
    have hs' : s∈seeds := by
      rw [show seeds=MathFleet.W104.BaseThirteen.survivors by decide +kernel]
      exact hs
    obtain ⟨p,hp,horb⟩ := slot_standard _ _ (Nat.ne_of_gt hpos) hunit hfour (all_seeds s t hs' ht)
    exact Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,horb.trans hsame⟩
  change (A.image (orbit 26)).card≤25
  calc
    _ ≤ (positives.toFinset.image (orbit 26)).card := Finset.card_le_card hincl
    _ ≤ positives.toFinset.card := Finset.card_image_le
    _ = 25 := by decide +kernel

#print axioms slot_standard
#print axioms upper_of_normalization
end MathFleet.W104.Degree26Upper
