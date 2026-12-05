import BicliqueCover
import BicliqueResiduals

namespace Erdos142Interval90.BicliqueResidualJoin

open FourTermInterval Erdos142Interval90.BicliqueCover Erdos142Interval90.BicliqueResiduals

private theorem interleave_contains {leftWord rightWord combined : Nat} {s : Nat → Bool}
    (evenBits : ∀ i : Fin 23, leftWord.testBit i.val = combined.testBit (2*i.val))
    (oddBits : ∀ i : Fin 22, rightWord.testBit i.val = combined.testBit (2*i.val+1))
    (left : Contained 23 leftWord (fun i => s (2*i)))
    (right : Contained 22 rightWord (fun i => s (2*i+1))) : Contained 45 combined s := by
  intro i hi hs
  by_cases parity : i%2=0
  · have eq : 2*(i/2) = i := by omega
    have small : i/2 < 23 := by omega
    have picked : s (2*(i/2)) = true := eq.symm ▸ hs
    have bit := (evenBits ⟨i/2,small⟩).symm.trans (left _ small picked)
    simpa only [eq] using bit
  · have eq : 2*(i/2)+1 = i := by omega
    have small : i/2 < 22 := by omega
    have picked : s (2*(i/2)+1) = true := eq.symm ▸ hs
    have bit := (oddBits ⟨i/2,small⟩).symm.trans (right _ small picked)
    simpa only [eq] using bit

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem first_pair_upper {s : Nat → Bool} (free : Free s 45)
    (left : Contained 23 7790828 (fun i => s (2*i)))
    (right : Contained 22 229409 (fun i => s (2*i+1))) : count s 0 45 ≤ 17 :=
  first_upper free (interleave_contains (by decide +kernel) (by decide +kernel) left right)

theorem second_pair_upper {s : Nat → Bool} (free : Free s 45)
    (left : Contained 23 4284935 (fun i => s (2*i)))
    (right : Contained 22 1522182 (fun i => s (2*i+1))) : count s 0 45 ≤ 16 :=
  second_upper free (interleave_contains (by decide +kernel) (by decide +kernel) left right)

private theorem word_free {m : Nat}
    (h : ∀ a : Fin 45, ∀ d : Fin 15, 0 < d.val → a.val+3*d.val < 45 →
      ¬ (m.testBit a.val = true ∧ m.testBit (a.val+d.val) = true ∧
        m.testBit (a.val+2*d.val) = true ∧ m.testBit (a.val+3*d.val) = true)) :
    Free m.testBit 45 := by
  intro a d hd hl h0 h1 h2 h3
  exact h ⟨a,by omega⟩ ⟨d,by omega⟩ hd hl ⟨h0,h1,h2,h3⟩

private theorem contained_of_fin {w m : Nat} {s : Nat → Bool}
    (h : ∀ i : Fin w, s i.val = true → m.testBit i.val = true) : Contained w m s :=
  fun i hi => h ⟨i,hi⟩

theorem first_pair_attained : ∃ s : Nat → Bool, Free s 45 ∧
    Contained 23 7790828 (fun i => s (2*i)) ∧ Contained 22 229409 (fun i => s (2*i+1)) ∧
    count s 0 45 = 17 := by
  refine ⟨(23213560061010 : Nat).testBit, word_free (by decide +kernel),
    contained_of_fin (by decide +kernel), contained_of_fin (by decide +kernel), by decide +kernel⟩

theorem second_pair_attained : ∃ s : Nat → Bool, Free s 45 ∧
    Contained 23 4284935 (fun i => s (2*i)) ∧ Contained 22 1522182 (fun i => s (2*i+1)) ∧
    count s 0 45 = 16 := by
  refine ⟨(19976136949813 : Nat).testBit, word_free (by decide +kernel),
    contained_of_fin (by decide +kernel), contained_of_fin (by decide +kernel), by decide +kernel⟩

#print axioms first_pair_upper
#print axioms second_pair_upper
#print axioms first_pair_attained
#print axioms second_pair_attained

end Erdos142Interval90.BicliqueResidualJoin
