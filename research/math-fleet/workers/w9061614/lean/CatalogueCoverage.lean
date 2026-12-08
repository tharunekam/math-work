import Deletion

namespace Erdos142Interval90.FortyWitnesses

/-- The catalogue only needs the orientation with more than 20 points on the left. -/
def CoversHeavy (listed : Nat → Prop) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → count s 0 90 = 40 → 20 < count s 0 45 →
    ∃ w, listed w ∧ ∀ i, i < 90 → s i = w.testBit i

private def reflect (s : Nat → Bool) (i : Nat) : Bool := s (89-i)

-- The interval reversal and counting arguments come from the stock-checked W382 saturated-half proof.
private theorem reflect_free {s : Nat → Bool} (free : Free s 90) : Free (reflect s) 90 := by
  intro a d positive within p0 p1 p2 p3
  have e0 : 89-(a+3*d)+3*d=89-a := by omega
  have e1 : 89-(a+3*d)+2*d=89-(a+d) := by omega
  have e2 : 89-(a+3*d)+d=89-(a+2*d) := by omega
  exact free (89-(a+3*d)) d positive (by omega) p3
    (by simpa only [reflect,e2] using p2)
    (by simpa only [reflect,e1] using p1)
    (by simpa only [reflect,e0] using p0)

private theorem reflect_count (s : Nat → Bool) (i n : Nat) (within : i+n ≤ 90) :
    count (reflect s) i n = count s (90-i-n) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have rest := ih (i+1) (by omega)
    have base : 90-(i+1)-n = 90-i-(n+1) := by omega
    have last : 90-i-(n+1)+n = 89-i := by omega
    have append : count s (90-i-(n+1)) (n+1) =
        count s (90-i-(n+1)) n + (if s (89-i) then 1 else 0) := by
      rw [count_append,last]
      simp only [count,Nat.add_zero]
    rw [count,rest,base,append]
    exact Nat.add_comm _ _

private theorem free_of_agree {s t : Nat → Bool} {n : Nat}
    (agree : ∀ i, i < n → s i = t i) (h : Free s n) : Free t n := by
  intro a d hd hn
  rw [←agree a (by omega), ←agree (a+d) (by omega),
      ←agree (a+2*d) (by omega), ←agree (a+3*d) hn]
  exact h a d hd hn

private theorem saturated_of_agree {s t : Nat → Bool} {n : Nat}
    (agree : ∀ i, i < n → s i = t i) (h : Saturated s n) : Saturated t n := by
  intro p hp off hf
  apply h p hp ((agree p hp).trans off)
  apply free_of_agree (s := insertPoint t p) _ hf
  intro i hi
  simp [insertPoint, agree i hi]

/-- Certified maximality of the words in both orientations leaves a single
coverage requirement for the heavy-left 40-point boards. -/
theorem upper_of_catalogue_coverage {listed : Nat → Prop}
    (coverage : CoversHeavy listed)
    (maximal : ∀ w, listed w → Saturated w.testBit 90 ∧ Saturated (fun i => w.testBit (89-i)) 90)
    (s : Nat → Bool) (hs : Free s 90) : count s 0 90 ≤ 40 := by
  apply upper_of_unbalanced_saturation _ s hs
  intro t ht h40 hUnbalanced
  by_cases heavy : 20 < count t 0 45
  · obtain ⟨w, hw, h⟩ := coverage t ht h40 heavy
    exact saturated_of_agree (fun i hi => (h i hi).symm) (maximal w hw).1
  · have halves := count_append t 0 45 45
    change count t 0 90 = count t 0 45 + count t 45 45 at halves
    have htotal : count (reflect t) 0 90 = 40 :=
      (reflect_count t 0 90 (by decide)).trans h40
    have left : count (reflect t) 0 45 = count t 45 45 := reflect_count t 0 45 (by decide)
    obtain ⟨w, hw, h⟩ := coverage (reflect t) (reflect_free ht) htotal (by omega)
    apply saturated_of_agree (s := fun i => w.testBit (89-i)) _ (maximal w hw).2
    intro i hi
    have hh := h (89-i) (by omega)
    have inv : 89-(89-i) = i := by omega
    simpa only [reflect,inv] using hh.symm

#print axioms upper_of_catalogue_coverage
/-- It suffices to cover the 21+19 boards once dense left halves have a
40-point ceiling. Reversing the ambient board before deletion means only
the listed orientation needs a saturation certificate. -/
theorem upper_of_twenty_one_nineteen {listed : Nat → Prop}
    (dense : ∀ t : Nat → Bool, Free t 90 → 23 ≤ count t 0 45 → count t 0 90 ≤ 40)
    (coverage : ∀ t : Nat → Bool, Free t 90 → count t 0 45 = 21 → count t 45 45 = 19 →
      ∃ w, listed w ∧ ∀ i, i < 90 → t i = w.testBit i)
    (maximal : ∀ w, listed w → Saturated w.testBit 90)
    (s : Nat → Bool) (hs : Free s 90) : count s 0 90 ≤ 40 := by
  by_cases small : count s 0 90 ≤ 40
  · exact small
  exfalso
  obtain ⟨t, ht, h41⟩ := exists_forty_one s hs (count s 0 90 - 41) (by omega)
  have exclude (u : Nat → Bool) (hu : Free u 90) (size : count u 0 90 = 41)
      (heavy : 20 < count u 0 45) : False := by
    by_cases large : 23 ≤ count u 0 45
    · have bound := dense u hu large
      omega
    refine excludes_shallow_forty_one ?_ u hu size heavy (by omega)
    intro v hv left right
    obtain ⟨w, listedWord, agree⟩ := coverage v hv left right
    exact saturated_of_agree (fun i hi => (agree i hi).symm) (maximal w listedWord)
  by_cases heavy : 20 < count t 0 45
  · exact exclude t ht h41 heavy
  have halves : count t 0 90 = count t 0 45 + count t 45 45 := count_append t 0 45 45
  have total : count (reflect t) 0 90 = 41 := (reflect_count t 0 90 (by decide)).trans h41
  have left : count (reflect t) 0 45 = count t 45 45 := reflect_count t 0 45 (by decide)
  exact exclude (reflect t) (reflect_free ht) total (by omega)

#print axioms upper_of_twenty_one_nineteen

end Erdos142Interval90.FortyWitnesses
