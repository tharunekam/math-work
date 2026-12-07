import Window33Screen
import GroupedMask

namespace Erdos142Interval90.DenseWindowCeiling45
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open Erdos142Interval90.PhysicalDecision
open Erdos142Interval90.Window33 (OnWindow OffWindow placed)

def capacity (a v : Nat) :=
  count (fun i => !((OffWindow a v ||| forbidden (OnWindow a v) 14).testBit i)) 0 45

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem all_placements : ∀ a : Fin 13,
    Dense33.targets.all (fun v => decide (capacity a.val v ≤ 21)) = true := by
  decide +kernel

private theorem padded {s : Nat → Bool} (free : Free s 90) (a : Nat) (fits : a+33 ≤ 45)
    (dense : 19 ≤ count s a 33) : count s 0 45 ≤ 21 := by
  let t := fun j => s (a+j)
  have inner : Free t 33 := free_translate free (by omega)
  have numerous : 19 ≤ count t 0 33 := by simpa only [t,count_translate,Nat.add_zero] using dense
  let v := mask t 0 33
  have member : v ∈ Dense33.targets := Dense33.classified inner numerous
  obtain ⟨known,absent⟩ := placed (s:=s) fits (rfl : mask t 0 33 = v)
  have limit : capacity a v ≤ 21 :=
    of_decide_eq_true (List.all_eq_true.mp (all_placements ⟨a,by omega⟩) v member)
  apply Nat.le_trans _ limit
  apply count_mono
  intro i lo hi selected
  have clear : (OffWindow a v).testBit i = false :=
    Bool.eq_false_iff.mpr (fun hit => Bool.noConfusion (selected.symm.trans (absent i hit)))
  have ban : (forbidden (OnWindow a v) 14).testBit i = false :=
    forbidden_clear free known (by omega : i < 90) selected 14
  rw [Nat.testBit_or,clear,ban]
  rfl

/-- Nineteen points in any consecutive 33 sites leave at most two additional points in the enclosing 45. -/
theorem ceiling {s : Nat → Bool} (free : Free s 45) (a : Nat) (fits : a+33 ≤ 45)
    (dense : 19 ≤ count s a 33) : count s 0 45 ≤ 21 := by
  let t := fun i => decide (i < 45) && s i
  have legal : Free t 90 := by
    intro x d pos _ h0 h1 h2 h3
    simp only [t,Bool.and_eq_true,decide_eq_true_eq] at h0 h1 h2 h3
    exact free x d pos h3.1 h0.2 h1.2 h2.2 h3.2
  have same (b n : Nat) (h : b+n ≤ 45) : count t b n = count s b n := by
    apply count_agree
    intro i _ hi
    simp only [t,decide_eq_true (by omega : i<45),Bool.true_and]
  have hit : 19 ≤ count t a 33 := by rw [same a 33 fits]; exact dense
  simpa only [same 0 45 (by decide)] using padded legal a fits hit

/-- A 22-point half has at most 18 points in each of its thirteen width-33 windows. -/
theorem avoids_dense_window {s : Nat → Bool} (free : Free s 45) (large : 22 ≤ count s 0 45)
    (a : Nat) (fits : a+33 ≤ 45) : count s a 33 ≤ 18 := by
  by_cases small : count s a 33 ≤ 18
  · exact small
  · have bound := ceiling free a fits (by omega)
    omega

theorem sparse_three {s : Nat → Bool} (free : Free s 45) (front : count s 0 12 ≤ 3) :
    count s 0 45 ≤ 21 := by
  by_cases small : count s 0 45 ≤ 21
  · exact small
  · have inner := avoids_dense_window free (by omega) 12 (by decide)
    have split : count s 0 45 = count s 0 12 + count s 12 33 := count_append s 0 12 33
    omega

#print axioms ceiling
#print axioms avoids_dense_window
#print axioms sparse_three
end Erdos142Interval90.DenseWindowCeiling45
