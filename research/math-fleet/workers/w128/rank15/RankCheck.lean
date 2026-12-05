import IntervalSearch

namespace FourTermInterval.MaskRank

/-- Every point selected in the window has its corresponding mask bit set. -/
def Covered (s : Nat → Bool) (width mask : Nat) : Prop :=
  ∀ i, i < width → s i = true → mask.testBit i = true

private theorem count_mono {s t : Nat → Bool} (start length : Nat)
    (h : ∀ i, start ≤ i → i < start+length → s i = true → t i = true) :
    count s start length ≤ count t start length := by
  induction length generalizing start with
  | zero => simp [count]
  | succ n ih =>
    have tail := ih (start+1) (fun i hlo hhi => h i (by omega) (by omega))
    have head := h start (by omega) (by omega)
    cases hs : s start <;> cases ht : t start <;> simp_all [count] <;> omega

def toggle (mask i : Nat) : Nat := mask ^^^ (2^i)

/-- Clearing a position omitted by the selector preserves coverage. -/
theorem covered_toggle {s : Nat → Bool} {w m i : Nat} (hm : Covered s w m)
    (off : s i = false) : Covered s w (toggle m i) := by
  intro j hj hs
  have ne : i ≠ j := by rintro rfl; simp_all
  simp [toggle, Nat.testBit_xor, ne, hm j hj hs]

def terms (a d : Nat) := [a, a+d, a+2*d, a+3*d]

private theorem omitted {s : Nat → Bool} {w a d : Nat} (hf : Free s w)
    (hd : 0 < d) (hend : a + 3*d < w) : ∃ i ∈ terms a d, s i = false := by
  cases h0 : s a <;> cases h1 : s (a+d) <;> cases h2 : s (a+2*d) <;> cases h3 : s (a+3*d)
  all_goals first
    | exact ⟨a, by simp [terms], h0⟩
    | exact ⟨a+d, by simp [terms], h1⟩
    | exact ⟨a+2*d, by simp [terms], h2⟩
    | exact ⟨a+3*d, by simp [terms], h3⟩
    | exact False.elim (hf a d hd hend h0 h1 h2 h3)

/-- Code zero uses the mask population. A positive code encodes an arithmetic
progression, with start (code−1) mod w and step (code−1)/w + 1. -/
def checkRow (w : Nat) (rank code : Nat → Nat) (m : Nat) : Bool :=
  let c := code m
  if c = 0 then decide (count m.testBit 0 w ≤ rank m) else
    let a := (c-1)%w
    let d := (c-1)/w+1
    decide (a+3*d < w) &&
      (terms a d).all fun i => decide (toggle m i < m ∧ rank (toggle m i) ≤ rank m)

/-- A local row checker suffices to certify every lookup against every covered
progression-free selector. The four predecessors at an AP row have smaller masks. -/
theorem sound {w limit : Nat} {rank code : Nat → Nat}
    (valid : ∀ m, m < limit → checkRow w rank code m = true)
    (m : Nat) (hm : m < limit) {s : Nat → Bool} (hf : Free s w) (hc : Covered s w m) :
    count s 0 w ≤ rank m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have h := valid m hm
    by_cases zero : code m = 0
    · have base : count m.testBit 0 w ≤ rank m := by simpa [checkRow, zero] using h
      exact Nat.le_trans (count_mono 0 w (fun i _ hlt => hc i (by omega))) base
    · let a := (code m-1)%w
      let d := (code m-1)/w+1
      have checks : a+3*d < w ∧ (terms a d).all
          (fun i => decide (toggle m i < m ∧ rank (toggle m i) ≤ rank m)) = true := by
        simpa only [checkRow, zero, if_false, Bool.and_eq_true, decide_eq_true_eq, a, d] using h
      have hd : 0 < d := Nat.zero_lt_succ _
      obtain ⟨i, hi, off⟩ := omitted hf hd checks.1
      obtain ⟨smaller, cap⟩ := of_decide_eq_true (List.all_eq_true.mp checks.2 i hi)
      exact Nat.le_trans (ih (toggle m i) smaller (by omega) (covered_toggle hc off)) cap

#print axioms sound
end FourTermInterval.MaskRank
