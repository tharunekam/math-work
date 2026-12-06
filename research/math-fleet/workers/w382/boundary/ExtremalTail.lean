import ExactPrefixDecision
import QuarterCatalogue

namespace Erdos142Interval90.Boundary.ExtremalTail
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema FourTermInterval.GroupedMask

/-- The earliest point of an increasing progression must be absent whenever the
other three points occur in the final 23-site interval. -/
def forbidden (tail i : Nat) : Bool :=
  (List.range 14).any fun offset =>
    let d := offset+1
    decide (22 ≤ i+d ∧ i+3*d < 45) &&
      (tail.testBit (i+d-22) && (tail.testBit (i+2*d-22) && tail.testBit (i+3*d-22)))

def kept (available tail : Nat) :=
  available &&& mask (fun i => !(forbidden tail i)) 0 22

theorem clear {u : Nat → Bool} (free : Free u 45) {i : Nat} (on : u i = true) :
    forbidden (mask (fun j => u (22+j)) 0 23) i = false := by
  apply Bool.eq_false_iff.mpr
  intro rejected
  obtain ⟨offset,_,hit⟩ := List.any_eq_true.mp rejected
  let d := offset+1
  let tail := mask (fun j => u (22+j)) 0 23
  change (decide (22 ≤ i+d ∧ i+3*d < 45) &&
    (tail.testBit (i+d-22) && (tail.testBit (i+2*d-22) && tail.testBit (i+3*d-22)))) = true at hit
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨⟨lo,room⟩,one,two,three⟩ := hit
  have site (j : Nat) (low : 22 ≤ j) (high : j < 45) (bit : tail.testBit (j-22) = true) :
      u j = true := by
    have actual := mask_testBit (fun t => u (22+t)) 0 23 (j-22) (by omega)
    change (mask (fun t => u (22+t)) 0 23).testBit (j-22) = true at bit
    simpa only [Nat.zero_add,show 22+(j-22)=j by omega] using actual.symm.trans bit
  have positive : 0 < d := Nat.zero_lt_succ offset
  exact free i d positive room on (site _ lo (by omega) one) (site _ (by omega) (by omega) two)
    (site _ (by omega) room three)

theorem exclusion {s : Nat → Bool} {cs : List Nat} {k : Nat}
    (known : CapsValid cs) (height : bound cs 23 ≤ 14) (free : Free s 90) (pos : 0 < k)
    (front : Local 22 (allowed (mask s 0 45)) k)
    (paired : ∀ t ∈ Erdos142Interval90.QuarterCatalogue.targets,
      Local 22 (kept (allowed (mask s 0 45)) t) (k-1)) :
    count s 0 90 ≤ count s 0 45 + (k+13) := by
  let u := fun j => s (45+j)
  let v := fun j => u (22+j)
  have wholeRight : Free u 45 := free_translate free (by decide : 45+45≤90)
  have lastFree : Free v 23 := free_translate wholeRight (by decide : 22+23≤45)
  have firstFree : Free u 22 := by
    intro a d hd room one two three four
    exact wholeRight a d hd (by omega) one two three four
  have supported (i : Nat) (hi : i < 22) (on : u i = true) :
      (allowed (mask s 0 45)).testBit i = true := allowed_at free hi on
  have countFront := front u firstFree supported
  have countLast := bound_sound known wholeRight 22 23 (by decide)
  have same : count v 0 23 = count u 22 23 := by simp only [v,count_translate,Nat.add_zero]
  have part : count u 0 45 = count u 0 22 + count u 22 23 := count_append u 0 22 23
  have right : count u 0 45 = count s 45 45 := by simp only [u,count_translate,Nat.add_zero]
  have whole : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  by_cases dense : 14 ≤ count v 0 23
  · have member := Erdos142Interval90.QuarterCatalogue.classified lastFree dense
    have reduced := paired (mask v 0 23) member
    have use : count u 0 22 ≤ k-1 := by
      apply reduced u firstFree
      intro i hi on
      have empty := clear wholeRight on
      change forbidden (mask v 0 23) i = false at empty
      simp only [kept,Nat.testBit_and,Bool.and_eq_true]
      refine ⟨supported i hi on, ?_⟩
      rw [mask_testBit _ _ _ _ hi,Nat.zero_add]
      simp [empty]
    omega
  · omega

def checks (k left : Nat) : Bool :=
  ExactPrefix.verify 22 22 (allowed left) k &&
    Erdos142Interval90.QuarterCatalogue.targets.all
      (fun t => ExactPrefix.verify 22 22 (kept (allowed left) t) (k-1))

theorem checked {s : Nat → Bool} {cs : List Nat} {k : Nat}
    (known : CapsValid cs) (height : bound cs 23 ≤ 14) (free : Free s 90) (pos : 0 < k)
    (verified : checks k (mask s 0 45) = true) :
    count s 0 90 ≤ count s 0 45 + (k+13) := by
  obtain ⟨first,every⟩ := Bool.and_eq_true_iff.mp verified
  exact exclusion known height free pos (ExactPrefix.verify_sound first)
    (fun t member => ExactPrefix.verify_sound (List.all_eq_true.mp every t member))

end Erdos142Interval90.Boundary.ExtremalTail
