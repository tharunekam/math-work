import EvenShiftGap
import ShellMembers
import ShellRatios

namespace A154258.RatioClassification

open Nat A154258.OddIndexGaps A154258.ShellMembers A154258.ShellRatios A154258.RatioChain

/-- Consecutive distinct elements of the admissible Fibonacci shift set. -/
def Next (a b : ℕ) : Prop :=
  IsShift a ∧ IsShift b ∧ a < b ∧ ∀ z, IsShift z → z ≤ a ∨ b ≤ z

def EvenGap (a b : ℕ) : Prop :=
  ∃ i : ℕ, 0<i ∧ a=fib (2*i+2)+fib (i+2)^2 ∧ b=fib (2*i+4)+1

private theorem even_region {a b : ℕ} (n : ℕ) (hn : Next a b)
    (hl : fib (2*n+12)+1 ≤ a) (hu : b ≤ fib (2*n+13)+1) : 6*b ≤ 7*a := by
  exact enclosure IsShift a b hn.2.2.1 hn.2.2.2 _ _ (even_members n) hl hu (even_edges n)

private theorem odd_region {a b : ℕ} (n : ℕ) (hn : Next a b)
    (hl : fib (2*n+13)+1 ≤ a) (hu : b ≤ fib (2*n+14)+1) :
    6*b ≤ 7*a ∨ EvenGap a b := by
  let l := fib (2*n+12)+fib (n+7)^2
  by_cases h : b ≤ l
  · left
    exact enclosure IsShift a b hn.2.2.1 hn.2.2.2 _ _
      (odd_members n) hl h (odd_prefix_edges n)
  · right
    have inL : IsShift l := from_indices _ _ (by omega) (by omega) (by omega)
    have la : l ≤ a := (hn.2.2.2 l inL).resolve_right h
    have split (z : ℕ) (hz : IsShift z) : z ≤ l ∨ fib (2*n+14)<z := by
      obtain ⟨s,t,hs,ht,_,rfl⟩ := hz
      have bound := A154258.EvenShiftGap.shift_gap (n+5) s t (by omega) (by omega) (by omega)
      simpa only [show 2*(n+5)+2=2*n+12 by omega,
        show 2*(n+5)+4=2*n+14 by omega] using bound
    have sa := split a hn.1
    have sb := split b hn.2.1
    have ab := hn.2.2.1
    have eqA : a=l := by omega
    have eqB : b=fib (2*n+14)+1 := by omega
    refine ⟨n+5,by omega,?_,?_⟩
    · simpa only [show 2*(n+5)+2=2*n+12 by omega] using eqA
    · simpa only [show 2*(n+5)+4=2*n+14 by omega] using eqB

private theorem straddles (a start extra : ℕ) (hl : fib start+1 ≤ a)
    (hu : a < fib (start+extra)+1) :
    ∃ m : ℕ, start ≤ m ∧ fib m+1 ≤ a ∧ a < fib (m+1)+1 := by
  induction extra generalizing start with
  | zero =>
    simp only [Nat.add_zero] at hu
    omega
  | succ extra ih =>
    by_cases h : a < fib (start+1)+1
    · exact ⟨start,Nat.le_refl _,hl,h⟩
    · have hu' : a < fib ((start+1)+extra)+1 := by
        simpa only [show start+1+extra=start+(extra+1) by omega] using hu
      obtain ⟨m,hm,l,u⟩ := ih (start+1) (by omega) hu'
      exact ⟨m,by omega,l,u⟩

/-- Beyond 144, every consecutive ratio above seven sixths is the gap
ending one above an even-indexed Fibonacci number. -/
theorem classify_large {a b : ℕ} (hn : Next a b) (hsize : 145 ≤ a)
    (hr : 7*a < 6*b) : EvenGap a b := by
  have hl : fib 12+1 ≤ a := by
    have h₀ : fib 12=144 := by decide
    omega
  have hu : a < fib (12+a)+1 := by
    have h₀ := le_fib_self (show 5 ≤ 12+a by omega)
    omega
  obtain ⟨m,hm,lo,up⟩ := straddles a 12 a hl hu
  have inU := single_plus_one (m+1) (by omega)
  have hi := (hn.2.2.2 _ inU).resolve_left (by omega)
  let n := m/2-6
  have rem : m=2*n+12 ∨ m=2*n+13 := by dsimp [n]; omega
  rcases rem with h | h
  · rw [h] at lo hi
    have := even_region n hn lo hi
    omega
  · rw [h] at lo hi
    rcases odd_region n hn lo hi with hbound | gap
    · omega
    · exact gap

theorem even_gap_ratio {a b : ℕ} (h : EvenGap a b) : 7*a < 6*b := by
  obtain ⟨i,hi,rfl,rfl⟩ := h
  by_cases hsmall : i < 5
  · have H : i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases H with rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i=n+5 := ⟨i-5,by omega⟩
    simpa only [show 2*(n+5)+2=2*n+12 by omega,
      show 2*(n+5)+4=2*n+14 by omega] using boundary_ratio n

#print axioms classify_large
#print axioms even_gap_ratio

end A154258.RatioClassification
