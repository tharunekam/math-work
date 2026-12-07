import BalancedCrossingCore

namespace Erdos142Interval90.BalancedCrossing

def inner67 (s : Nat → Bool) (i : Nat) : Bool := decide (i < 67) && s i

def withFarSite (s : Nat → Bool) (p i : Nat) : Bool :=
  decide (i < 67 ∨ i = p) && s i

/-- In a balanced crossing, the first right site lies in positions 45 through 66. -/
theorem first_right_in_inner {a d : Nat} (room : a+3*d < 90) (second : a+d < 45) :
    a+2*d < 67 := by omega

private theorem balanced_mono {s t : Nat → Bool} (lift : ∀ i, s i = true → t i = true)
    (hit : HasBalancedCrossing s) : HasBalancedCrossing t := by
  obtain ⟨a,d,hd,room,second,third,sites⟩ := hit
  exact ⟨a,d,hd,room,second,third,lift _ sites.1,lift _ sites.2.1,
    lift _ sites.2.2.1,lift _ sites.2.2.2⟩

/-- Fixing the complete first half and the first 22 sites of the second half
makes every remaining balanced-crossing obstruction unary in the 23 far sites. -/
theorem balanced_crossing_iff_far_site (s : Nat → Bool) :
    HasBalancedCrossing s ↔ HasBalancedCrossing (inner67 s) ∨
      ∃ p, 67 ≤ p ∧ p < 90 ∧ s p = true ∧ HasBalancedCrossing (withFarSite s p) := by
  constructor
  · rintro ⟨a,d,hd,room,second,third,sites⟩
    have h0 : a < 67 := by omega
    have h1 : a+d < 67 := by omega
    have h2 := first_right_in_inner room second
    by_cases h3 : a+3*d < 67
    · left
      refine ⟨a,d,hd,room,second,third,?_⟩
      simpa [FourSites,inner67,h0,h1,h2,h3] using sites
    · right
      refine ⟨a+3*d,by omega,room,sites.2.2.2,a,d,hd,room,second,third,?_⟩
      simpa [FourSites,withFarSite,h0,h1,h2] using sites
  · rintro (inner | ⟨p,_,_,_,hit⟩)
    · exact balanced_mono (fun i h => (Bool.and_eq_true_iff.mp h).2) inner
    · exact balanced_mono (fun i h => (Bool.and_eq_true_iff.mp h).2) hit

theorem free_iff_inner_and_far {s : Nat → Bool} (other : PassesOtherProgressions s) :
    FourTermInterval.Free s 90 ↔ ¬HasBalancedCrossing (inner67 s) ∧
      ∀ p, 67 ≤ p → p < 90 → s p = true → ¬HasBalancedCrossing (withFarSite s p) := by
  constructor
  · intro free
    have no := ((split_crossings s).mp free).2
    exact ⟨fun yes => no ((balanced_crossing_iff_far_site s).mpr (Or.inl yes)),
      fun p lo hi on yes => no ((balanced_crossing_iff_far_site s).mpr
        (Or.inr ⟨p,lo,hi,on,yes⟩))⟩
  · rintro ⟨inner,far⟩
    refine (split_crossings s).mpr ⟨other,?_⟩
    intro yes
    rcases (balanced_crossing_iff_far_site s).mp yes with hit | ⟨p,lo,hi,on,hit⟩
    · exact inner hit
    · exact far p lo hi on hit

#print axioms first_right_in_inner
#print axioms balanced_crossing_iff_far_site
#print axioms free_iff_inner_and_far
end Erdos142Interval90.BalancedCrossing
