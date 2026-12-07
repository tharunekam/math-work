prelude
import RowDAGSoundness

namespace CyclicHall.RowDAG

/-- One translate fits if all its residue classes lie in the proposed support. -/
def covers (support : α → Bool) (phase : List α) : Bool := phase.all support

/-- Drop the positions already paid for by the seed row. -/
def outside (base : α → Bool) (phase : List α) : List α :=
  phase.filter (fun x => !(base x))

theorem covers_outside (base support : α → Bool)
    (hb : ∀ a, base a = true → support a = true) (phase : List α) :
    covers support (outside base phase) = covers support phase := by
  induction phase with
  | nil => rfl
  | cons a t ih =>
    cases ha : base a with
    | false => simpa [covers, outside, ha] using congrArg (fun b => support a && b) ih
    | true => simpa [covers, outside, ha, hb a ha] using ih

/-- Keep phases which could fit in the extra-site budget, using the seed normalization. -/
def paidOptions (base : α → Bool) (keep : List α → Bool) (row : List (List α)) :
    List (List α) := (row.map (outside base)).filter keep

theorem paid_supported (base support : α → Bool) (keep : List α → Bool)
    (hb : ∀ a, base a = true → support a = true)
    (hk : ∀ phase, covers support phase = true → keep phase = true)
    (row : List (List α)) :
    (paidOptions base keep row).any (covers support) = row.any (covers support) := by
  induction row with
  | nil => rfl
  | cons a t ih =>
    have he := covers_outside base support hb a
    cases hs : covers support a with
    | true =>
      have hpos : covers support (outside base a) = true := he.trans hs
      simp [paidOptions, hk _ hpos, hs, hpos]
    | false =>
      have hn : covers support (outside base a) = false := he.trans hs
      cases hkeep : keep (outside base a) <;>
        simpa [paidOptions, hkeep, hs, hn] using ih

/-- A fixed supported phase discharges that label before the row recursion begins. -/
def freeCount (free : Row → Bool) (rows : List Row) : Nat :=
  (rows.filter free).length

def paidRows (free : List (List α) → Bool) (base : α → Bool)
    (keep : List α → Bool) (rows : List (List (List α))) : List (List (List α)) :=
  (((rows.filter (fun row => !(free row))).map (paidOptions base keep)).filter
    (fun options => !(options.isEmpty)))

/-- Exact agreement between all original translated rows and the certificate preprocessing.
Impossible phases and empty rows are removed and free rows are counted once. -/
theorem preprocess_score (base support : α → Bool) (keep : List α → Bool)
    (free : List (List α) → Bool)
    (hb : ∀ a, base a = true → support a = true)
    (hk : ∀ phase, covers support phase = true → keep phase = true)
    (hf : ∀ row, free row = true → row.any (covers support) = true)
    (rows : List (List (List α))) :
    score (covers support) rows =
      freeCount free rows + score (covers support) (paidRows free base keep rows) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases hfree : free row with
    | true =>
      simp [score, paidRows, freeCount, hfree, hf row hfree] at ih ⊢
      omega
    | false =>
      have he := paid_supported base support keep hb hk row
      cases hrow : paidOptions base keep row with
      | nil =>
        have hn : row.any (covers support) = false := he.symm.trans (by rw [hrow]; rfl)
        simp [score, paidRows, freeCount, hfree, hrow, hn] at ih ⊢
        exact ih
      | cons p ps =>
        rw [hrow] at he
        cases hs : row.any (covers support) <;> have ht := he.trans hs <;>
          simp [score, paidRows, freeCount, hfree, hrow, hs, ht] at ih ⊢ <;> omega

#print axioms covers_outside
#print axioms paid_supported
#print axioms preprocess_score
end CyclicHall.RowDAG

namespace CyclicHall.RowDAG

theorem score_perm (fits : Mask → Bool)
    {rows sorted : List (List Mask)} (eqv : rows.Perm sorted) :
    score fits rows = score fits sorted := by
  induction eqv with
  | nil => rfl
  | cons x _ ih => simp [score, ih]
  | swap a b xs => simp [score]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem seed_score_lt (base support : α → Bool) (keep : List α → Bool)
    (free : List (List α) → Bool)
    (hb : ∀ a, base a = true → support a = true)
    (hk : ∀ phase, covers support phase = true → keep phase = true)
    (hf : ∀ row, free row = true → row.any (covers support) = true)
    (rows : List (List (List α))) (sorted : List (List (List α)))
    (horder : (paidRows free base keep rows).Perm sorted)
    (possible : List α → Prop) (join : List α → List α → List α)
    (size_ok : ∀ phase, covers support phase = true → possible phase)
    (join_ok : ∀ x y, covers support x = true → covers support y = true →
      covers support (join x y) = true)
    (demand : Nat) (cert : Rejection join possible sorted demand []) :
    score (covers support) rows < freeCount free rows + demand := by
  rw [preprocess_score base support keep free hb hk hf rows,
      score_perm (covers support) horder]
  exact Nat.add_lt_add_left (sound (covers support) size_ok join_ok cert rfl) _

#print axioms CyclicHall.RowDAG.seed_score_lt
end CyclicHall.RowDAG
