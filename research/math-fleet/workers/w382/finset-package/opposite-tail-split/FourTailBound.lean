import EndpointLift

namespace W382Interval

theorem lastFourAtMostThree {s : Nat → Bool} (hf : Free s 94) :
    countOn s 90 4 ≤ 3 := by
  have no : ¬ (s 90 = true ∧ s 91 = true ∧ s 92 = true ∧ s 93 = true) :=
    hf 90 1 (by decide) (by decide)
  cases a : s 90 <;> cases b : s 91 <;> cases c : s 92 <;> cases d : s 93 <;>
    simp [countOn,mark,a,b,c,d] at *

def missingTail (s : Nat → Bool) : Nat :=
  if s 90 then (if s 91 then (if s 92 then 3 else 2) else 1) else 0

theorem missingTail_lt (s : Nat → Bool) : missingTail s < 4 := by
  cases a : s 90 <;> cases b : s 91 <;> cases c : s 92 <;> simp [missingTail,a,b,c]

theorem missingTail_spec {s : Nat → Bool} (size : countOn s 90 4 = 3)
    {i : Nat} (lo : 90 ≤ i) (hi : i < 94) : s i = decide (i ≠ 90 + missingTail s) := by
  have which : i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 := by omega
  rcases which with rfl | rfl | rfl | rfl <;>
    cases a : s 90 <;> cases b : s 91 <;> cases c : s 92 <;> cases d : s 93 <;>
      simp [countOn,mark,missingTail,a,b,c,d] at *

def extendedSite (word missing i : Nat) : Bool :=
  if i < 90 then Nat.testBit word i else decide (i ≠ 90 + missing)

def progressionWitness (word missing code : Nat) : Bool :=
  let d := code / 94
  let a := code % 94
  decide (0 < d ∧ a + 3*d < 94 ∧ extendedSite word missing a = true ∧
    extendedSite word missing (a+d) = true ∧ extendedSite word missing (a+2*d) = true ∧
    extendedSite word missing (a+3*d) = true)

theorem failFromWitness {s : Nat → Bool} {w j code : Nat}
    (ag : agree s (extendedSite w j) 94)
    (verified : progressionWitness w j code = true) : ¬ Free s 94 := by
  intro hf
  let d := code / 94
  let a := code % 94
  change decide (0 < d ∧ a + 3*d < 94 ∧ extendedSite w j a = true ∧
    extendedSite w j (a+d) = true ∧ extendedSite w j (a+2*d) = true ∧
    extendedSite w j (a+3*d) = true) = true at verified
  obtain ⟨hd,hi,p₀,p₁,p₂,p₃⟩ := of_decide_eq_true verified
  exact hf a d hd hi ⟨(ag a (by omega)).trans p₀,(ag (a+d) (by omega)).trans p₁,
    (ag (a+2*d) (by omega)).trans p₂,(ag (a+3*d) hi).trans p₃⟩

theorem bound94FromCertificates {words : List Nat}
    (cap : ∀ s, Free s 90 → countOn s 0 90 ≤ 40)
    (covers : complete (words.map Nat.testBit) 90 40)
    (checks : ∀ w ∈ words, ∀ j < 4, ∃ c, progressionWitness w j c = true) :
    ∀ s, Free s 94 → countOn s 0 94 ≤ 42 := by
  intro s good
  have old : Free s 90 := restrictFree good (by decide)
  have left := cap s old
  have right := lastFourAtMostThree good
  have total : countOn s 0 94 = countOn s 0 90 + countOn s 90 4 :=
    joinCount s 0 90 4
  by_cases small : countOn s 0 94 ≤ 42
  · exact small
  have front : countOn s 0 90 = 40 := by omega
  have back : countOn s 90 4 = 3 := by omega
  obtain ⟨t,mem,eqFront⟩ := covers s old front
  obtain ⟨w,ok,rfl⟩ := List.mem_map.mp mem
  obtain ⟨c,hc⟩ := checks w ok (missingTail s) (missingTail_lt s)
  refine False.elim (failFromWitness (s := s) (w := w) (j := missingTail s) (code := c) ?_ hc good)
  intro i hi
  by_cases before : i < 90
  · simpa only [extendedSite,if_pos before] using eqFront i before
  · simpa only [extendedSite,if_neg before] using missingTail_spec back (i := i) (by omega) hi

end W382Interval
