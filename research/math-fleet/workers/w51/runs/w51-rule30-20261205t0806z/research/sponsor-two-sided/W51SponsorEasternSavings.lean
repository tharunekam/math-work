import W51FiniteConeReconstruction
import W51SponsorRightOnly

/-! A nonempty eastern half can strictly reduce the population needed to
keep the physical center alternating through a prescribed finite horizon. -/
namespace W51.SponsorEasternSavings

open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30PeriodTwoCoupled (altCol)
open Rule30PeriodTwoWidth13 (wtH testBit_enc)
open W51.SponsorTwoSidedPopulation (config Pass)
open W51.SponsorTwoSidedOrbit (mask)
open W51.SponsorTwoSidedPacked (agrees_iff)

set_option maxRecDepth 32768
set_option maxHeartbeats 0

open W51.SponsorRightOnly (mask_congr)

def WhiteRight (x : Int → Bool) (h : Nat) := ∀ p : Int, 1≤p → p≤h → x p=false
def Alternates (x : Int → Bool) (h : Nat) := ∀ t, t≤h → evol x t 0=altCol t

private theorem rigidity (h code cost : Nat) (pass : Pass altCol code h)
    (blank : ∀ j : Fin h, config true code ((j.val+1:Nat):Int)=false)
    (weight : wtH (2*h) (mask (config true code) h)=cost)
    (x : Int → Bool) (right : WhiteRight x h) (alt : Alternates x h) :
    wtH (2*h) (mask x h)=cost := by
  have center : x 0=true := alt 0 (Nat.zero_le _)
  have domain (p : Int) (lo : 0≤p) (hi : p≤h) : x p=config true code p := by
    by_cases zero : p=0
    · subst p; exact center
    · obtain ⟨j,rfl⟩ : ∃ j : Nat, p=((j+1:Nat):Int) := ⟨p.toNat-1,by omega⟩
      exact (right _ (by omega) hi).trans (blank ⟨j,by omega⟩).symm
  have same := W51.FiniteConeReconstruction.recover x (config true code) h domain
    (fun t le => (alt t le).trans (pass t le).symm)
  rw [mask_congr h same,weight]

def Saving (h cost : Nat) := (∃ y, Pass altCol y h ∧ wtH (2*h) y=cost) ∧
  ∀ x, WhiteRight x h → Alternates x h → wtH (2*h) (mask x h)=cost+1

theorem at23 : Saving 23 9 := by
  refine ⟨⟨1099780527109,(agrees_iff _ _ _).mp (by decide +kernel),by decide +kernel⟩,?_⟩
  exact rigidity 23 21991373739013 10 ((agrees_iff _ _ _).mp (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem at37 : Saving 37 13 := by
  refine ⟨⟨1157447097755440133,(agrees_iff _ _ _).mp (by decide +kernel),by decide +kernel⟩,?_⟩
  exact rigidity 37 5904115550682664473605 14 ((agrees_iff _ _ _).mp (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem at41 : Saving 41 15 := by
  refine ⟨⟨1180902393282096862213,(agrees_iff _ _ _).mp (by decide +kernel),by decide +kernel⟩,?_⟩
  exact rigidity 41 1517061390068969132856325 16 ((agrees_iff _ _ _).mp (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

#print axioms at23
#print axioms at37
#print axioms at41
end W51.SponsorEasternSavings
