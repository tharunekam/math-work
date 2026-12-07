prelude
import Init.Omega
import Init.Data.List.Lemmas
import FlipTransfer

namespace Rule30CheckerPulse
open Rule30SharpFlipTransfer (Orbit Law tick)

def checker (z : Int) : Bool := decide (z%2=1)

def patch (sites : List Int) (z : Int) : Bool :=
  if z ∈ sites then !(checker z) else checker z

def update (x : Int → Bool) (z : Int) : Bool := tick (x (z-1)) (x z) (x (z+1))

def orbit (sites : List Int) : Orbit
  | 0 => patch sites
  | n+1 => update (orbit sites n)

theorem orbit_law (sites : List Int) : Law (orbit sites) := fun _ _ => rfl

theorem stationary (z : Int) : update checker z = checker z := by
  by_cases hz : z%2=1
  · have l : ¬ (z-1)%2=1 := by omega
    have r : ¬ (z+1)%2=1 := by omega
    simp [update,checker,tick,hz,l,r]
  · have l : (z-1)%2=1 := by omega
    have r : (z+1)%2=1 := by omega
    simp [update,checker,tick,hz,l,r]

private theorem step0 (z : Int) : update (patch [-2,0]) z = patch [-1,1] z := by
  by_cases h : (-3 : Int) ≤ z ∧ z ≤ 2
  · have choices : z=(-3 : Int) ∨ z=(-2 : Int) ∨ z=(-1 : Int) ∨ z=(0 : Int) ∨ z=(1 : Int) ∨ z=(2 : Int) := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · have n0 : (z-1 : Int) ∉ ([-2,0] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have n1 : (z : Int) ∉ ([-2,0] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have n2 : (z+1 : Int) ∉ ([-2,0] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have n3 : (z : Int) ∉ ([-1,1] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    simpa only [update,patch,n0,n1,n2,n3,if_false] using stationary z

private theorem step1 (z : Int) : update (patch [-1,1]) z = patch [-2,-1,1,2] z := by
  by_cases h : (-3 : Int) ≤ z ∧ z ≤ 3
  · have choices : z=(-3 : Int) ∨ z=(-2 : Int) ∨ z=(-1 : Int) ∨ z=(0 : Int) ∨ z=(1 : Int) ∨ z=(2 : Int) ∨ z=(3 : Int) := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · have n0 : (z-1 : Int) ∉ ([-1,1] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have n1 : (z : Int) ∉ ([-1,1] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have n2 : (z+1 : Int) ∉ ([-1,1] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have n3 : (z : Int) ∉ ([-2,-1,1,2] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    simpa only [update,patch,n0,n1,n2,n3,if_false] using stationary z

private theorem step2 (z : Int) : update (patch [-2,-1,1,2]) z = patch [2,3] z := by
  by_cases h : (-3 : Int) ≤ z ∧ z ≤ 4
  · have choices : z=(-3 : Int) ∨ z=(-2 : Int) ∨ z=(-1 : Int) ∨ z=(0 : Int) ∨ z=(1 : Int) ∨ z=(2 : Int) ∨ z=(3 : Int) ∨ z=(4 : Int) := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · have n0 : (z-1 : Int) ∉ ([-2,-1,1,2] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have n1 : (z : Int) ∉ ([-2,-1,1,2] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have n2 : (z+1 : Int) ∉ ([-2,-1,1,2] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have n3 : (z : Int) ∉ ([2,3] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    simpa only [update,patch,n0,n1,n2,n3,if_false] using stationary z

private theorem step3 (z : Int) : update (patch [2,3]) z = patch [4] z := by
  by_cases h : (1 : Int) ≤ z ∧ z ≤ 5
  · have choices : z=(1 : Int) ∨ z=(2 : Int) ∨ z=(3 : Int) ∨ z=(4 : Int) ∨ z=(5 : Int) := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · have n0 : (z-1 : Int) ∉ ([2,3] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have n1 : (z : Int) ∉ ([2,3] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have n2 : (z+1 : Int) ∉ ([2,3] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have n3 : (z : Int) ∉ ([4] : List Int) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    simpa only [update,patch,n0,n1,n2,n3,if_false] using stationary z

theorem row3 : orbit [-2,0] 3 = patch [2,3] := by
  have a : orbit [-2,0] 1 = patch [-1,1] := funext step0
  have b : orbit [-2,0] 2 = patch [-2,-1,1,2] := by
    change update (orbit [-2,0] 1) = _
    rw [a]
    exact funext step1
  change update (orbit [-2,0] 2) = _
  rw [b]
  exact funext step2

theorem row4 : orbit [-2,0] 4 = patch [4] := by
  change update (orbit [-2,0] 3) = _
  rw [row3]
  exact funext step3

theorem west_stable (n : Nat) (z : Int) (hz : z ≤ 1) :
    orbit [-2,0] (3+n) z = checker z := by
  induction n generalizing z with
  | zero =>
    rw [show 3+0=3 by decide,row3]
    have h : z ∉ ([2,3] : List Int) := by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
    simp [patch,h]
  | succ n ih =>
    change update (orbit [-2,0] (3+n)) z = _
    by_cases e : z=1
    · subst z
      simp only [update,show (1:Int)-1=0 by decide,ih 0 (by decide),ih 1 (by decide)]
      cases orbit [-2,0] (3+n) (1+1 : Int) <;> decide +kernel
    · simpa only [update,ih (z-1) (by omega),ih z hz,ih (z+1) (by omega)] using stationary z

theorem unique_center_pulse (t : Nat) : orbit [-2,0] t 0 = decide (t=0) := by
  by_cases small : t<3
  · have cases3 : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases cases3 with rfl | rfl | rfl <;> decide +kernel
  · have h := west_stable (t-3) 0 (by decide)
    rw [show 3+(t-3)=t by omega] at h
    simpa [checker,show t≠0 by omega] using h

theorem translated_single (t : Nat) (z : Int) :
    orbit [-2,0] (4+t) z = orbit [0] t (z-4) := by
  induction t generalizing z with
  | zero =>
    rw [show 4+0=4 by decide,row4]
    change patch [4] z = patch [0] (z-4)
    have mod : (z-4)%2=z%2 := by omega
    by_cases h : z=4
    · subst z; decide +kernel
    · have h' : z-4≠0 := by omega
      simp [patch,checker,h,h',mod]
  | succ t ih =>
    change update (orbit [-2,0] (4+t)) z = update (orbit [0] t) (z-4)
    simp only [update,ih,show z-1-4=z-4-1 by omega,show z+1-4=z-4+1 by omega]

end Rule30CheckerPulse
#print axioms Rule30CheckerPulse.stationary
#print axioms Rule30CheckerPulse.row3
#print axioms Rule30CheckerPulse.row4
#print axioms Rule30CheckerPulse.west_stable
#print axioms Rule30CheckerPulse.unique_center_pulse
#print axioms Rule30CheckerPulse.translated_single
