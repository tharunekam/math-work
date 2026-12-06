import CertifiedPhaseWindow

/-! Checkpoint certificates for consecutive trace-recurrence windows. -/

namespace W91.CertifiedPhaseBlocks

open W91.BosePhaseWindow

variable {F : Type*} [Field F]

private abbrev state (t n : F) (s : F × F) (i : ℕ) : F × F :=
  states t n s.1 s.2 i

private def step (t n : F) (s : F × F) : F × F :=
  (s.2, t * s.2 - n * s.1)

private theorem state_add (t n : F) (s : F × F) (a b : ℕ) :
    state t n s (a + b) = state t n (state t n s a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change step t n (state t n s (a + b)) = step t n (state t n (state t n s a) b)
    exact congrArg (step t n) ih

variable [DecidableEq F]

/-- The last state is returned only if every preceding first coordinate avoids one. -/
def scan (t n : F) : ℕ → F × F → Option (F × F)
  | 0, s => some s
  | k + 1, s => if s.1 = 1 then none else scan t n k (step t n s)

private theorem scan_sound (t n : F) (k : ℕ) (s e : F × F)
    (h : scan t n k s = some e) :
    state t n s k = e ∧ ∀ i < k, (state t n s i).1 ≠ 1 := by
  induction k generalizing s with
  | zero =>
    have he : s = e := by simpa [scan] using h
    exact ⟨he, by intro i hi; omega⟩
  | succ k ih =>
    have hs : s.1 ≠ 1 := by
      intro hbad
      simp [scan, hbad] at h
    have hn : scan t n k (step t n s) = some e := by
      simpa [scan, hs] using h
    obtain ⟨hend, hgood⟩ := ih _ hn
    have shift (i : ℕ) : state t n s (i + 1) = state t n (step t n s) i := by
      have hone : state t n s 1 = step t n s := by
        rcases s with ⟨u, v⟩
        rfl
      simpa only [Nat.one_add, Nat.succ_eq_add_one, hone] using state_add t n s 1 i
    refine ⟨(shift k).trans hend, ?_⟩
    intro i hi
    cases i with
    | zero => exact hs
    | succ i =>
      rw [shift]
      exact hgood i (by omega)

/-- Each entry specifies the number of steps and the state reached after those steps. -/
def accepts (t n : F) : List (ℕ × (F × F)) → F × F → Bool
  | [], _ => true
  | (k, e) :: cs, s => decide (scan t n k s = some e) && accepts t n cs e

private theorem accepts_sound (t n : F) (cs : List (ℕ × (F × F))) (s : F × F)
    (h : accepts t n cs s = true) :
    ∀ i < (cs.map Prod.fst).sum, (state t n s i).1 ≠ 1 := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨k, e⟩ := c
    have hpair : scan t n k s = some e ∧ accepts t n cs e = true := by
      simpa [accepts] using h
    obtain ⟨hend, hgood⟩ := scan_sound t n k s e hpair.1
    intro i hi
    by_cases hshort : i < k
    · exact hgood i hshort
    · have hadd : k + (i - k) = i := by omega
      have ht : i - k < (cs.map Prod.fst).sum := by
        simp only [List.map_cons, List.sum_cons] at hi
        omega
      have he : state t n s i = state t n e (i - k) := calc
        state t n s i = state t n s (k + (i - k)) := congrArg (state t n s) hadd.symm
        _ = state t n (state t n s k) (i - k) := state_add t n s k (i - k)
        _ = state t n e (i - k) := congrArg (fun z => state t n z (i - k)) hend
      rw [he]
      exact ih e hpair.2 (i - k) ht

/-- The window conclusion has the exact form required by
`W91.CertifiedPhaseWindow.interval_of_checks`. -/
theorem avoid_of_chunks (t n u v : F) (L : ℕ) (cs : List (ℕ × (F × F)))
    (hlen : (cs.map Prod.fst).sum = L) (h : accepts t n cs (u, v) = true) :
    ∀ i : Fin L, (states t n u v i.val).1 ≠ 1 := by
  intro i
  exact accepts_sound t n cs (u, v) h i.val (by rw [hlen]; exact i.isLt)

end W91.CertifiedPhaseBlocks
