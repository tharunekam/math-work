import IntervalMonotone
import Orientation

namespace Erdos142Interval90.SpanReduction

open FourTermInterval FourTermInterval.Endpoint Erdos142Interval90.Orientation

/-- Dense selections in 90 positions have a sparse initial 45-site interval. -/
def InitialCap : Prop :=
  ∀ s : Nat → Bool, Free s 90 → 41 ≤ count s 0 90 → count s 0 45 ≤ 22

private theorem append_count (s : Nat → Bool) (i a b : Nat) :
    count s i (a+b) = count s i a + count s (i+a) b := by
  induction b with
  | zero => simp [count]
  | succ b ih =>
    rw [Nat.add_succ, count_snoc, ih, count_snoc, Nat.add_assoc i a b, Nat.add_assoc]

/-- Right padding preserves every selected point of the original interval. -/
theorem initial_cap_shorter (cap : InitialCap) {s : Nat → Bool} {n : Nat}
    (hn : 45 ≤ n) (hn' : n ≤ 90) (free : Free s n) (large : 41 ≤ count s 0 n) :
    count s 0 45 ≤ 22 := by
  let ext (x : Nat) := decide (x < n) && s x
  have padded : Free ext 90 := by
    intro a d hd _ h0 h1 h2 h3
    simp only [ext, Bool.and_eq_true_iff, decide_eq_true_eq] at h0 h1 h2 h3
    exact free a d hd h3.1 h0.2 h1.2 h2.2 h3.2
  have agree (k : Nat) (hk : k ≤ n) : count s 0 k = count ext 0 k := by
    apply count_agree
    intro x _ hx
    simp [ext, show x < n by omega]
  have total := count_mono_width ext 0 hn'
  rw [← agree n (by omega)] at total
  rw [agree 45 hn]
  exact cap ext padded (by omega)

/-- For a dense selection on 45+d sites the two length-45 windows overlap
in at most three occupied sites. Each outer fringe contains at least 19 points. -/
theorem overlap_profile (cap : InitialCap) {s : Nat → Bool} {d : Nat}
    (hd : d ≤ 45) (free : Free s (45+d)) (large : 41 ≤ count s 0 (45+d)) :
    count s 0 45 ≤ 22 ∧ count s d 45 ≤ 22 ∧ 19 ≤ count s 0 d ∧
    19 ≤ count s 45 d ∧ count s d (45-d) ≤ 3 := by
  have left := initial_cap_shorter cap (by omega) (by omega) free large
  have flip := count_reflect s (45+d) 0 (45+d) (by omega)
  simp only [Nat.zero_add, Nat.sub_self] at flip
  have right := initial_cap_shorter cap (by omega) (by omega) (free_reflect free)
    (by omega : 41 ≤ count (reflect (45+d) s) 0 (45+d))
  have flip45 := count_reflect s (45+d) 0 45 (by omega)
  rw [show 45+d-(0+45) = d by omega] at flip45
  rw [flip45] at right
  have totalL := append_count s 0 45 d
  have totalR := append_count s 0 d 45
  have first := append_count s 0 d (45-d)
  simp only [Nat.zero_add] at totalL totalR first
  rw [show d+45 = 45+d by omega] at totalR
  rw [show d+(45-d) = 45 by omega] at first
  exact ⟨left,right,by omega,by omega,by omega⟩

theorem upper77 (cap : InitialCap) (width32 : Upper 32 18) : Upper 77 40 := by
  intro s free
  apply Nat.le_of_not_lt
  intro h
  have profile := overlap_profile cap (d := 32) (by decide) free (by omega)
  have lower := profile.2.2.1
  have small := width32 s (fun a d hd hi => free a d hd (by omega))
  omega

/-- The remaining cases have a definite span, both endpoints, exact size 41,
and at most three occupied sites in their length-45 window overlap. -/
def SpanCase (s : Nat → Bool) (d : Nat) : Prop :=
  s 0 = true ∧ s (44+d) = true ∧ count s 0 (45+d) = 41 ∧
  19 ≤ count s 0 d ∧ 19 ≤ count s 45 d ∧ count s d (45-d) ≤ 3

theorem stitch (cap : InitialCap) (width32 : Upper 32 18)
    (exclude : ∀ d, 33 ≤ d → d ≤ 45 → ∀ s, Free s (45+d) → SpanCase s d → False) :
    Upper 90 40 := by
  have each (r : Nat) (hr : r ≤ 13) : Upper (77+r) 40 := by
    induction r with
    | zero => exact upper77 cap width32
    | succ r ih =>
      have prev := ih (by omega)
      apply plateau prev
      intro s free first last
      apply Nat.le_of_not_lt
      intro over
      have limit := deletion prev s free
      have eq : 45+(33+r) = 77+r+1 := by omega
      have orig : Free s (45+(33+r)) := eq.symm ▸ free
      have exactSize : count s 0 (45+(33+r)) = 41 := by rw [eq]; omega
      obtain ⟨_,_,lo,hi,mid⟩ := overlap_profile cap (by omega) orig (by omega)
      apply exclude (33+r) (by omega) (by omega) s orig
      exact ⟨first, by simpa only [show 44+(33+r) = 77+r by omega] using last,
        exactSize,lo,hi,mid⟩
  exact each 13 (by decide)

#print axioms overlap_profile
#print axioms upper77
#print axioms stitch

end Erdos142Interval90.SpanReduction
