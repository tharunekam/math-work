import Degree28NegativeIndex
import Degree28Chart
import Degree28Four
import BaseFourteen
import FleetResearch.W23.A401119.Orbit
namespace MathFleet.W104.Degree28Upper
open MathFleet.W23.A401119 MathFleet.W104.Degree28Chart MathFleet.W104.Degree28 OMA.S_oeis_a401119
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem slot_standard (d c : ℕ) (hd : d≠0) (hu : Nat.gcd d 268435455=1)
    (hf : diffUnif 28 d=4) (valid : check d c=true) :
    ∃ p ∈ positives, orbit 28 p=orbit 28 d := by
  by_cases hz : c=0
  · have hnot := MathFleet.W104.Degree28Four.excludes_ambient hd hf
    change d%15∉([1,2,4,8] : List ℕ) at hnot
    simp [check,hz,hu,hnot] at valid
  · simp only [check,if_neg hz,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at valid
    rcases valid with ⟨hj,hr,⟨_,hp⟩ | ⟨hk,⟨_,he⟩ | ⟨_,he⟩⟩⟩
    · refine ⟨rotated d c,hp,orbit_eq_of_mem (by decide) ?_⟩
      exact Finset.mem_image.mpr ⟨shift c,Finset.mem_range.mpr hj,rfl⟩
    · have hrot := diffUnif_shift_mod 28 d (shift c) (by decide) hd hr
      change diffUnif 28 (rotated d c)=diffUnif 28 d at hrot
      have hneg := negativeKey_sound (c/128)
      rw [he,hf] at hrot
      omega
    · have hrot := diffUnif_shift_mod 28 d (shift c) (by decide) hd hr
      change diffUnif 28 (rotated d c)=diffUnif 28 d at hrot
      have hinv := diffUnif_eq_of_mod_inverse 28 (rotated d c) (keyAt (c/128))
        (by decide) hr hk he
      have hneg := negativeKey_sound (c/128)
      rw [hf] at hrot
      omega

def Normalization : Prop :=
  ∀ d ∈ Finset.Icc 1 268435454, Nat.gcd d 268435455=1 → diffUnif 28 d=4 →
    ∃ s ∈ MathFleet.W104.BaseFourteen.survivors, ∃ t<16385,
      0<s+16383*t ∧ Nat.gcd (s+16383*t) 268435455=1 ∧ diffUnif 28 (s+16383*t)=4 ∧
        orbit 28 (s+16383*t)=orbit 28 d

theorem upper_of_normalization (normalize : Normalization) : a 28≤3 := by
  classical
  let A := (Finset.Icc 1 (2^28-2)).filter (fun d => Nat.gcd d (2^28-1)=1 ∧ diffUnif 28 d=4)
  have hincl : A.image (orbit 28) ⊆ positives.toFinset.image (orbit 28) := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hi,hu,hf⟩ := Finset.mem_filter.mp hd
    obtain ⟨s,hs,t,ht,hpos,hunit,hfour,hsame⟩ := normalize d hi hu hf
    have hs' : s∈seeds := by
      rw [show seeds=MathFleet.W104.BaseFourteen.survivors by decide +kernel]
      exact hs
    obtain ⟨p,hp,horb⟩ := slot_standard _ _ (Nat.ne_of_gt hpos) hunit hfour (all_seeds s t hs' ht)
    exact Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,horb.trans hsame⟩
  change (A.image (orbit 28)).card≤3
  calc
    _ ≤ (positives.toFinset.image (orbit 28)).card := Finset.card_le_card hincl
    _ ≤ positives.toFinset.card := Finset.card_image_le
    _ = 3 := by decide +kernel

#print axioms slot_standard
#print axioms upper_of_normalization
end MathFleet.W104.Degree28Upper
