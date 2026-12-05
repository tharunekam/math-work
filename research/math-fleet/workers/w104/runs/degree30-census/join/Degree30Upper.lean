import Degree30NegativeIndex
import Degree30Chart
import Degree30Ten
import BaseFifteen
import FleetResearch.W23.A401119.Orbit
namespace MathFleet.W104.Degree30Upper
open MathFleet.W23.A401119 MathFleet.W104.Degree30Chart MathFleet.W104.Degree30 OMA.S_oeis_a401119
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem slot_standard (d c : ℕ) (hd : d≠0) (hu : Nat.gcd d 1073741823=1)
    (hf : diffUnif 30 d=4) (valid : check d c=true) :
    ∃ p ∈ positives, orbit 30 p=orbit 30 d := by
  by_cases hz : c=0
  · have hpass := MathFleet.W104.Degree30Ten.passes_ambient hd hu hf
    simp [check,hz,hu,hpass] at valid
  · simp only [check,if_neg hz,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at valid
    rcases valid with ⟨hj,hr,⟨_,hp⟩ | ⟨hk,⟨_,he⟩ | ⟨_,he⟩⟩⟩
    · refine ⟨rotated d c,hp,orbit_eq_of_mem (by decide) ?_⟩
      exact Finset.mem_image.mpr ⟨shift c,Finset.mem_range.mpr hj,rfl⟩
    · have hrot := diffUnif_shift_mod 30 d (shift c) (by decide) hd hr
      change diffUnif 30 (rotated d c)=diffUnif 30 d at hrot
      have hneg := negativeKey_sound (c/128)
      rw [he,hf] at hrot
      omega
    · have hrot := diffUnif_shift_mod 30 d (shift c) (by decide) hd hr
      change diffUnif 30 (rotated d c)=diffUnif 30 d at hrot
      have hinv := diffUnif_eq_of_mod_inverse 30 (rotated d c) (keyAt (c/128))
        (by decide) hr hk he
      have hneg := negativeKey_sound (c/128)
      rw [hf] at hrot
      omega

def Normalization : Prop :=
  ∀ d ∈ Finset.Icc 1 1073741822, Nat.gcd d 1073741823=1 → diffUnif 30 d=4 →
    ∃ s ∈ MathFleet.W104.BaseFifteen.survivors, ∃ t<32769,
      0<s+32767*t ∧ Nat.gcd (s+32767*t) 1073741823=1 ∧ diffUnif 30 (s+32767*t)=4 ∧
        orbit 30 (s+32767*t)=orbit 30 d

theorem upper_of_normalization (normalize : Normalization) : a 30≤17 := by
  classical
  let A := (Finset.Icc 1 (2^30-2)).filter (fun d => Nat.gcd d (2^30-1)=1 ∧ diffUnif 30 d=4)
  have hincl : A.image (orbit 30) ⊆ positives.toFinset.image (orbit 30) := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hi,hu,hf⟩ := Finset.mem_filter.mp hd
    obtain ⟨s,hs,t,ht,hpos,hunit,hfour,hsame⟩ := normalize d hi hu hf
    have hs' : s∈seeds := by
      rw [show seeds=MathFleet.W104.BaseFifteen.survivors by decide +kernel]
      exact hs
    obtain ⟨p,hp,horb⟩ := slot_standard _ _ (Nat.ne_of_gt hpos) hunit hfour (all_seeds s t hs' ht)
    exact Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,horb.trans hsame⟩
  change (A.image (orbit 30)).card≤17
  calc
    _ ≤ (positives.toFinset.image (orbit 30)).card := Finset.card_le_card hincl
    _ ≤ positives.toFinset.card := Finset.card_image_le
    _ = 17 := by decide +kernel

#print axioms slot_standard
#print axioms upper_of_normalization
end MathFleet.W104.Degree30Upper
