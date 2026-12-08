import UnarySupplierPath

namespace UnarySupplierPath

private theorem offsets_odd (g : Nat) (rest : List Nat) :
    offsets (g :: rest) % 2 = 1 := by
  induction rest generalizing g with
  | nil => rfl
  | cons h tail ih =>
    change (2 ^ width (h :: tail) + offsets (h :: tail)) % 2 = 1
    have hw : width (h :: tail) = (h + width tail) + 1 := by
      change h + 1 + width tail = (h + width tail) + 1
      omega
    rw [hw, Nat.pow_succ]
    have hodd := ih h
    omega

private theorem realize_offset (k d : Nat) (hodd : d % 2 = 1)
    (hbound : d < 2 ^ (k + 1)) :
    ∃ jumps : List Nat, width jumps = k + 1 ∧ offsets jumps = d := by
  induction k generalizing d with
  | zero =>
    refine ⟨[0], rfl, ?_⟩
    change 1 = d
    change d < 2 at hbound
    omega
  | succ k ih =>
    have hhigh : d < 2 ^ (k + 1) * 2 := by
      exact (Nat.pow_succ 2 (k + 1)) ▸ hbound
    by_cases hlow : d < 2 ^ (k + 1)
    · obtain ⟨jumps, hw, ho⟩ := ih d hodd hlow
      cases jumps with
      | nil => simp [width] at hw
      | cons g rest =>
        refine ⟨(g + 1) :: rest, ?_, ho⟩
        change g + 1 + width rest = k + 1 at hw
        change (g + 1) + 1 + width rest = (k + 1) + 1
        omega
    · have heven : (2 : Nat) ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have hodd' : (d - 2 ^ (k + 1)) % 2 = 1 := by omega
      have hbound' : d - 2 ^ (k + 1) < 2 ^ (k + 1) := by omega
      obtain ⟨jumps, hw, ho⟩ := ih (d - 2 ^ (k + 1)) hodd' hbound'
      refine ⟨0 :: jumps, ?_, ?_⟩
      · change 0 + 1 + width jumps = (k + 1) + 1
        omega
      · change 2 ^ width jumps + offsets jumps = d
        rw [hw, ho]
        omega

/-- At each positive width the possible offsets are exactly the odd numbers
strictly below the corresponding power of two. -/
theorem offsets_range_iff {w d : Nat} (hw : 0 < w) :
    (∃ jumps : List Nat, width jumps = w ∧ offsets jumps = d) ↔
    d % 2 = 1 ∧ d < 2 ^ w := by
  constructor
  · rintro ⟨jumps, rfl, rfl⟩
    refine ⟨?_, offsets_lt_scale jumps⟩
    cases jumps with
    | nil => exact False.elim (Nat.lt_irrefl 0 hw)
    | cons g rest => exact offsets_odd g rest
  · rintro ⟨hodd, hbound⟩
    cases w with
    | zero => omega
    | succ k => exact realize_offset k d hodd hbound

/-- The endpoints from a positive starting value are obtained by subtracting
each admissible odd offset from the scaled start. -/
theorem endpoint_range_iff {w v x : Nat} (hw : 0 < w) (hv : 0 < v) :
    (∃ jumps : List Nat, width jumps = w ∧ advance v jumps = x) ↔
    ∃ d : Nat, d % 2 = 1 ∧ d < 2 ^ w ∧ x + d = 2 ^ w * v := by
  constructor
  · rintro ⟨jumps, hwidth, rfl⟩
    have hmem := (offsets_range_iff (d := offsets jumps) hw).mp ⟨jumps, hwidth, rfl⟩
    refine ⟨offsets jumps, hmem.1, hmem.2, ?_⟩
    simpa only [hwidth] using cancel jumps v hv
  · rintro ⟨d, hodd, hbound, hx⟩
    obtain ⟨jumps, hwidth, hoff⟩ := (offsets_range_iff hw).mpr ⟨hodd, hbound⟩
    refine ⟨jumps, hwidth, ?_⟩
    have hcancel := cancel jumps v hv
    rw [hwidth, hoff] at hcancel
    omega


/-- An odd deficit below the scale occurs at every positive start. -/
theorem endpoint_deficit_iff {v w d : Nat} (hv : 0 < v) (hw : 0 < w) :
    (∃ xs : List Nat, width xs = w ∧ advance v xs + d = 2 ^ w * v) ↔
      d % 2 = 1 ∧ d < 2 ^ w := by
  refine Iff.trans ?_ (offsets_range_iff hw)
  constructor
  · rintro ⟨xs, hwidth, hend⟩
    refine ⟨xs, hwidth, ?_⟩
    have account := cancel xs v hv
    rw [hwidth] at account
    exact Nat.add_left_cancel (account.trans hend.symm)
  · rintro ⟨xs, hwidth, hoffsets⟩
    refine ⟨xs, hwidth, ?_⟩
    have account := cancel xs v hv
    rw [hwidth, hoffsets] at account
    exact account

end UnarySupplierPath
