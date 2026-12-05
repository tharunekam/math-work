import BicliqueCover
import PackingCheck

namespace Erdos142Interval90.BicliqueCaps

open FourTermInterval FourTermInterval.Packing Erdos142Interval90.BicliqueCover

private theorem count_mono {s t : Nat → Bool} (start width : Nat)
    (includes : ∀ i, start ≤ i → i < start+width → s i = true → t i = true) :
    count s start width ≤ count t start width := by
  induction width generalizing start with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have tail := ih (start+1) (fun i lo hi => includes i (by omega) (by omega))
    have head : (if s start then 1 else 0) ≤ (if t start then 1 else 0) := by
      cases chosen : s start with
      | false => simp
      | true => have picked := includes start (by omega) (by omega) chosen; simp [picked]
    exact Nat.add_le_add head tail

/-- Count all allowed positions before checking a more specific certificate. -/
theorem trivial_cap (w : Nat) : SoundCaps w (fun m => count m.testBit 0 w) := by
  intro m s _ contained
  exact count_mono 0 w (fun i _ hi => contained i (by omega))

def outside (w m : Nat) : List Nat := (List.range w).filter (fun i => !(m.testBit i))

/-- Only a packing certificate accepted by the interval checker may reduce an upper bound. -/
def certifiedCap (w : Nat) (entry : Nat → Option (Nat × Certificate)) (m : Nat) : Nat :=
  match entry m with
  | none => count m.testBit 0 w
  | some (b, t) => if check w b t [] (outside w m) then b else count m.testBit 0 w

theorem certified_sound (w : Nat) (entry : Nat → Option (Nat × Certificate)) :
    SoundCaps w (certifiedCap w entry) := by
  intro m s free contained
  have fallback := trivial_cap w m s free contained
  cases h : entry m with
  | none => simpa only [certifiedCap, h] using fallback
  | some pair =>
    obtain ⟨b, t⟩ := pair
    cases checked : check w b t [] (outside w m) with
    | false => simpa only [certifiedCap, h, checked, Bool.false_eq_true, if_false] using fallback
    | true =>
      simp only [certifiedCap, h, checked, if_true]
      apply sound free t [] (outside w m) (by simp) _ checked
      intro i hi
      obtain ⟨inRange, absent⟩ := List.mem_filter.mp hi
      have small := List.mem_range.mp inRange
      refine ⟨small, ?_⟩
      cases picked : s i with
      | false => rfl
      | true => simp [contained i small picked] at absent

/-- Combine a uniform interval bound with the mask-specific packing bounds. -/
theorem min_sound {w : Nat} {f g : Nat → Nat} (hf : SoundCaps w f) (hg : SoundCaps w g) :
    SoundCaps w (fun m => min (f m) (g m)) := by
  intro m s free contained
  have a := hf m s free contained
  have b := hg m s free contained
  exact Nat.le_min.mpr ⟨a,b⟩

#print axioms certified_sound
#print axioms min_sound

end Erdos142Interval90.BicliqueCaps
