import WindowBound90

namespace Erdos142Interval90.OriginNormalization
open FourTermInterval

private theorem first_selected (selection : Nat → Bool) (width : Nat)
    (positive : 0 < count selection 0 width) :
    ∃ first, first < width ∧ selection first = true ∧
      ∀ point < first, selection point = false := by
  induction width generalizing selection with
  | zero => simp [count] at positive
  | succ width ih =>
    cases head : selection 0 with
    | true =>
      refine ⟨0, by omega, head, ?_⟩
      intro point impossible
      omega
    | false =>
      have positiveTail : 0 < count (fun point => selection (1+point)) 0 width := by
        rw [count_translate, Nat.add_zero]
        simpa [count, head] using positive
      obtain ⟨first, inside, chosen, empty⟩ := ih _ positiveTail
      refine ⟨first+1, by omega, ?_, ?_⟩
      · simpa only [Nat.add_comm 1 first] using chosen
      · intro point before
        by_cases zero : point = 0
        · simpa only [zero] using head
        · have previous := empty (point-1) (by omega)
          simpa only [show 1+(point-1)=point by omega] using previous

private theorem count_zero (selection : Nat → Bool) (start width : Nat)
    (empty : ∀ point, start ≤ point → point < start+width → selection point = false) :
    count selection start width = 0 := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih =>
    have head := empty start (by omega) (by omega)
    have tail := ih (start+1) (fun point lower upper => empty point (by omega) (by omega))
    simp [count, head, tail]

def shifted (selection : Nat → Bool) (first point : Nat) : Bool :=
  if first+point < 90 then selection (first+point) else false

theorem shifted_free {selection : Nat → Bool} (free : Free selection 90) (first : Nat) :
    Free (shifted selection first) 90 := by
  intro start step positive _ p0 p1 p2 p3
  have lastWithin : first+(start+3*step) < 90 := by
    by_cases inside : first+(start+3*step) < 90
    · exact inside
    · simp [shifted, inside] at p3
  apply free (first+start) step positive (by omega)
  · simpa only [shifted, if_pos (by omega : first+start<90)] using p0
  · simpa only [shifted, if_pos (by omega : first+(start+step)<90), Nat.add_assoc] using p1
  · simpa only [shifted, if_pos (by omega : first+(start+2*step)<90), Nat.add_assoc] using p2
  · simpa only [shifted, if_pos lastWithin, Nat.add_assoc] using p3

private theorem shifted_count_inside (selection : Nat → Bool) (first start width : Nat)
    (inside : first+start+width ≤ 90) :
    count (shifted selection first) start width = count selection (first+start) width := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih =>
    have head : shifted selection first start = selection (first+start) :=
      if_pos (by omega)
    change (if shifted selection first start then 1 else 0) +
        count (shifted selection first) (start+1) width =
      (if selection (first+start) then 1 else 0) + count selection (first+start+1) width
    simpa only [head, Nat.add_assoc] using
      congrArg (fun amount => (if selection (first+start) then 1 else 0) + amount)
        (ih (start+1) (by omega))

theorem normalize {selection : Nat → Bool} (free : Free selection 90)
    (positive : 0 < count selection 0 45) :
    ∃ normalized : Nat → Bool,
      Free normalized 90 ∧ normalized 0 = true ∧
      count normalized 0 90 = count selection 0 90 ∧
      count selection 0 45 ≤ count normalized 0 45 := by
  obtain ⟨first, before, chosen, empty⟩ := first_selected selection 45 positive
  have leading : count selection 0 first = 0 :=
    count_zero selection 0 first (fun point _ within => empty point (by omega))
  have wholeSource : count selection 0 90 =
      count selection 0 first + count selection first (90-first) := by
    simpa only [show first+(90-first)=90 by omega, Nat.zero_add] using
      count_append selection 0 first (90-first)
  have wholeTarget : count (shifted selection first) 0 90 =
      count (shifted selection first) 0 (90-first) +
      count (shifted selection first) (90-first) first := by
    simpa only [show (90-first)+first=90 by omega, Nat.zero_add] using
      count_append (shifted selection first) 0 (90-first) first
  have tail : count (shifted selection first) (90-first) first = 0 := by
    apply count_zero
    intro point lower _
    simp [shifted, show ¬ first+point<90 by omega]
  have same := shifted_count_inside selection first 0 (90-first) (by omega)
  simp only [Nat.add_zero] at same
  have prefixSource : count selection 0 45 =
      count selection 0 first + count selection first (45-first) := by
    simpa only [show first+(45-first)=45 by omega, Nat.zero_add] using
      count_append selection 0 first (45-first)
  have prefixTarget : count (shifted selection first) 0 45 =
      count (shifted selection first) 0 (45-first) +
      count (shifted selection first) (45-first) first := by
    simpa only [show (45-first)+first=45 by omega, Nat.zero_add] using
      count_append (shifted selection first) 0 (45-first) first
  have prefixSame := shifted_count_inside selection first 0 (45-first) (by omega)
  simp only [Nat.add_zero] at prefixSame
  refine ⟨shifted selection first, shifted_free free first, ?_, by omega, by omega⟩
  simpa only [shifted, Nat.add_zero, if_pos (by omega : first<90)] using chosen

def OriginCase (population : Nat) : Prop :=
  ∀ selection : Nat → Bool, Free selection 90 → selection 0 = true →
    count selection 0 45 = population → count selection 0 90 ≤ 40

theorem upper_of_origin_cases
    (density : ∀ selection : Nat → Bool, Free selection 90 →
      41 ≤ count selection 0 90 → count selection 0 45 ≤ 22)
    (twentyOne : OriginCase 21) (twentyTwo : OriginCase 22)
    (selection : Nat → Bool) (free : Free selection 90)
    (dense : 21 ≤ count selection 0 45) : count selection 0 90 ≤ 40 := by
  apply Nat.le_of_not_lt
  intro large
  obtain ⟨normalized, freeNormalized, first, same, larger⟩ := normalize free (by omega)
  have upper := density normalized freeNormalized (by omega)
  have alternatives : count normalized 0 45 = 21 ∨ count normalized 0 45 = 22 := by omega
  rcases alternatives with one | two
  · have bound := twentyOne normalized freeNormalized first one
    omega
  · have bound := twentyTwo normalized freeNormalized first two
    omega

end Erdos142Interval90.OriginNormalization
