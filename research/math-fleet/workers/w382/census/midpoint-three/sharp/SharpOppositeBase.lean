import SparseEighteenBase
import SharpThreeExamples

namespace Erdos142Interval90.SparseMidpoint

def AttainingOpposite (w : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → Known (fun j => s (45+j)) 45 w →
    19 ≤ (List.range 45).countP s → ∃ v ∈ sharpWords, Known s 90 v

private def trimToSharpHalf (s : Nat → Bool) (w i : Nat) : Bool :=
  if i < 45 then s i else w.testBit (i-45)

theorem attaining_from_certificate {w : Nat} (size : (List.range 45).countP w.testBit = 21)
    (tree : Cert) (ok : check 90 40 sharpWords (w <<< 45) (omittedRight w) tree = true) : AttainingOpposite w := by
  intro s free known nineteen
  let t := trimToSharpHalf s w
  have sub (i : Nat) (on : t i = true) : s i = true := by
    by_cases early : i < 45
    · simpa only [t,trimToSharpHalf,if_pos early] using on
    · have bit : w.testBit (i-45) = true := by simpa only [t,trimToSharpHalf,if_neg early] using on
      have hit := (known (i-45) bit).2
      simpa only [show 45+(i-45)=i by omega] using hit
  have safe : Free t 90 := by
    intro a d pos room x y z u
    exact free a d pos room (sub _ x) (sub _ y) (sub _ z) (sub _ u)
  have tail (i : Nat) : t (45+i) = w.testBit i := by
    have large : ¬ 45+i < 45 := by omega
    simp only [t,trimToSharpHalf,if_neg large,show 45+i-45=i by omega]
  have base : Known (fun j => t (45+j)) 45 w := by
    intro i bit
    exact ⟨(known i bit).1,(tail i).trans bit⟩
  have front : Known t 90 (w <<< 45) := known_offset base (by decide)
  have gone (i : Nat) (member : i ∈ omittedRight w) : t i = false := by
    obtain ⟨present,blocked⟩ := List.mem_filter.mp member
    have late : ¬ i < 45 := by have := (List.mem_range'_1.mp present).1; omega
    simp only [t,trimToSharpHalf,if_neg late]
    simpa using blocked
  have first : (List.range 45).countP t = (List.range 45).countP s := by
    apply List.countP_congr
    intro i hi
    simp only [t,trimToSharpHalf,if_pos (List.mem_range.mp hi)]
  have second : (List.range 45).countP (fun j => t (45+j)) = 21 := by
    simpa only [tail] using size
  have add := count_split t 45 45
  have enough : 40 ≤ (List.range 90).countP t := by omega
  obtain ⟨v,listed,occupied⟩ := cover_of_check safe (by decide) enough tree _ _ front gone ok
  refine ⟨v,listed,?_⟩
  intro i hit
  exact ⟨(occupied i hit).1,sub i (occupied i hit).2⟩

#print axioms attaining_from_certificate
end Erdos142Interval90.SparseMidpoint
