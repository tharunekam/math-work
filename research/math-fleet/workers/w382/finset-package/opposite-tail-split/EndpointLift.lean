import IntervalCaps

namespace W382Interval

def agree (s t : Nat → Bool) (width : Nat) : Prop :=
  ∀ i, i < width → s i = t i

def complete (words : List (Nat → Bool)) (width wanted : Nat) : Prop :=
  ∀ s, Free s width → countOn s 0 width = wanted →
    ∃ t ∈ words, agree s t width

def addEndpoint (width : Nat) (t : Nat → Bool) (i : Nat) : Bool :=
  if i = width then true else t i

def successors (words : List (Nat → Bool)) (width : Nat) : List (Nat → Bool) :=
  (words.map (addEndpoint width)).filter fun t => checks t (width + 1)

theorem restrictFree {s : Nat → Bool} {j k : Nat} (h : Free s k) (bound : j ≤ k) : Free s j := by
  intro a d hd hend
  exact h a d hd (lt_of_lt_of_le hend bound)

theorem freeOfAgree {s t : Nat → Bool} {w : Nat} (hs : Free s w) (ag : agree s t w) : Free t w := by
  intro a d hd hend hits
  apply hs a d hd hend
  have h₀ := ag a (by omega)
  have h₁ := ag (a + d) (by omega)
  have h₂ := ag (a + 2 * d) (by omega)
  have h₃ := ag (a + 3 * d) hend
  simpa only [h₀,h₁,h₂,h₃] using hits

theorem checksOfFree {s : Nat → Bool} {w : Nat} (hf : Free s w) : checks s w = true := by
  unfold checks
  apply List.all_eq_true.mpr
  intro d _
  apply List.all_eq_true.mpr
  intro a ha
  have bound := List.mem_range.mp ha
  by_cases hz : d = 0
  · simp [hz]
  have no := hf a d (by omega) (by omega)
  cases h₀ : s a <;> cases h₁ : s (a + d) <;> cases h₂ : s (a + 2*d) <;>
    cases h₃ : s (a + 3*d) <;> simp_all

theorem capSucc {w k : Nat} (cap : ∀ s, Free s w → countOn s 0 w ≤ k) :
    ∀ s, Free s (w + 1) → countOn s 0 (w + 1) ≤ k + 1 := by
  intro s hs
  have prior := cap s (restrictFree hs (by omega))
  cases hw : s w <;> simp [countOn, mark, hw] <;> omega

theorem completeSucc {words : List (Nat → Bool)} {w k : Nat}
    (cap : ∀ s, Free s w → countOn s 0 w ≤ k)
    (catalogue : complete words w k) :
    complete (successors words w) (w + 1) (k + 1) := by
  intro s hs count
  have prior : Free s w := restrictFree hs (by omega)
  have upper := cap s prior
  have last : s w = true := by
    cases hw : s w with
    | false => simp [countOn, mark, hw] at count; omega
    | true => rfl
  have equal : countOn s 0 w = k := by
    simp [countOn, mark, last] at count
    omega
  obtain ⟨t, mem, ag⟩ := catalogue s prior equal
  have full : agree s (addEndpoint w t) (w + 1) := by
    intro i bound
    by_cases e : i = w
    · simpa [addEndpoint, e] using last
    · simpa [addEndpoint, e] using ag i (by omega)
  refine ⟨addEndpoint w t, ?_, full⟩
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨t,mem,rfl⟩, checksOfFree (freeOfAgree hs full)⟩

theorem emptySuccCap {words : List (Nat → Bool)} {w k : Nat}
    (cap : ∀ s, Free s w → countOn s 0 w ≤ k)
    (catalogue : complete words w k)
    (dead : successors words w = []) :
    ∀ s, Free s (w + 1) → countOn s 0 (w + 1) ≤ k := by
  intro s hs
  have upper := capSucc cap s hs
  by_cases hn : countOn s 0 (w + 1) ≤ k
  · exact hn
  have exactSize : countOn s 0 (w + 1) = k + 1 := by omega
  obtain ⟨t,mem,_⟩ := completeSucc cap catalogue s hs exactSize
  rw [dead] at mem
  simp at mem

theorem fullThree (s : Nat → Bool) (a : Nat) (h : 3 ≤ countOn s a 3) :
    s a = true ∧ s (a + 1) = true ∧ s (a + 2) = true := by
  cases h₀ : s a <;> cases h₁ : s (a + 1) <;> cases h₂ : s (a + 2) <;>
    simp [countOn, mark, h₀, h₁, h₂] at *

theorem ninetyThreeBoundary (s : Nat → Bool) (h : countOn s 0 93 = 42)
    (left : countOn s 0 90 ≤ 40) (right : countOn s 3 90 ≤ 40) :
    countOn s 0 90 = 40 ∨ countOn s 3 90 = 40 ∨
    (s 0 = true ∧ s 1 = true ∧ s 2 = true ∧
     s 90 = true ∧ s 91 = true ∧ s 92 = true) := by
  by_cases e : countOn s 0 90 = 40
  · exact Or.inl e
  right
  by_cases f : countOn s 3 90 = 40
  · exact Or.inl f
  right
  have front : countOn s 0 93 = countOn s 0 90 + countOn s 90 3 :=
    joinCount s 0 90 3
  have back : countOn s 0 93 = countOn s 0 3 + countOn s 3 90 :=
    joinCount s 0 3 90
  obtain ⟨a,b,c⟩ := fullThree s 0 (by omega)
  obtain ⟨d,i,j⟩ := fullThree s 90 (by omega)
  exact ⟨a,b,c,d,i,j⟩

end W382Interval
