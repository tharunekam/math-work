import E19PrunedTail

namespace E19TerminalCoverage
open E19IndexedCensus E19CensusInduction E19SurvivorRouter E19SurvivorSafety
open E19PaletteTransport E19PrunedTail E19PrunedH3Assembly E19Unordered

/-- Every representative either supports all further rows after the arithmetic
cut, or supplies checked first- and second-row successor classifications. -/
def Finished (source : Bank) : Prop :=
  ∀ p ∈ source.rows, (∃ colors code, allowsCut p colors code = true) ∨ ClosedTail p

theorem cut_case (p : List Nat) (colors code : Nat) (ok : allowsCut p colors code = true) :
    Finished (.leaf p) := by
  intro q h
  have eq : q = p := List.mem_singleton.mp h
  subst q
  exact Or.inl ⟨colors,code,ok⟩

theorem checked_case {p : List Nat} (checked : ClosedTail p) : Finished (.leaf p) := by
  intro q h
  have eq : q = p := List.mem_singleton.mp h
  subst q
  exact Or.inr checked

theorem append {a b : Bank} (lh : Finished a) (rh : Finished b) : Finished (.branch a b) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact lh p h
  · exact rh p h

private theorem select {bank : Bank} (finished : Finished bank) {old : List Nat}
    (known : Alternative bank old) (legal : Legal old) (nd : old.Nodup) :
    SafePrefix old ∨ ∃ p, Equivalent 12 old p ∧ ClosedTail p := by
  rcases known with safe | ⟨p,hp,iso⟩
  · exact Or.inl safe
  · rcases finished p hp with ⟨k,code,cut⟩ | closed
    · exact Or.inl (cut_is_safe legal nd iso cut)
    · exact Or.inr ⟨p,iso,closed⟩

private theorem one_model {p : List Nat} (h : ClosedTail p) : Tails (.leaf p) := by
  intro q mem
  have eq : q = p := List.mem_singleton.mp mem
  exact eq.symm ▸ h

private theorem retained {old p : List Nat} (iso : Equivalent 12 old p) :
    Alternative (.leaf p) old :=
  Or.inr ⟨p,by change p ∈ [p]; simp,iso⟩

theorem ten {bank : Bank} (former : AtNine bank) (finished : Finished bank) : ExactAt 10 := by
  intro rows legal nd size
  cases rows with
  | nil => simp at size
  | cons m old =>
    have prev : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
    have oldND := (List.nodup_cons.mp nd).2
    have nine : old.length = 9 := by simp only [List.length_cons] at size; omega
    rcases select finished (former old prev oldND nine) prev oldND with safe | ⟨p,iso,checked⟩
    · exact Or.inr (Or.inl (safe [m] legal))
    · exact classify_one (one_model checked) (retained iso) legal nd

theorem eleven {bank : Bank} (former : AtNine bank) (finished : Finished bank) : ExactAt 11 := by
  intro rows legal nd size
  cases rows with
  | nil => simp at size
  | cons n tail =>
    cases tail with
    | nil => simp at size
    | cons m old =>
      have prior : Legal (m :: old) := by cases legal with | extend h _ _ _ _ _ => exact h
      have prev : Legal old := by cases prior with | extend h _ _ _ _ _ => exact h
      have oldND := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
      have nine : old.length = 9 := by simp only [List.length_cons] at size; omega
      rcases select finished (former old prev oldND nine) prev oldND with safe | ⟨p,iso,checked⟩
      · exact Or.inr (Or.inl (safe [n,m] legal))
      · exact classify_two (one_model checked) (retained iso) legal nd
end E19TerminalCoverage
#print axioms E19TerminalCoverage.cut_case
#print axioms E19TerminalCoverage.checked_case
#print axioms E19TerminalCoverage.append
#print axioms E19TerminalCoverage.ten
#print axioms E19TerminalCoverage.eleven
