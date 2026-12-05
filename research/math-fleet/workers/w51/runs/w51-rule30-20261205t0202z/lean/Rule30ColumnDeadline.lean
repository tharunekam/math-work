import Rule30MirrorFirst

/-!
# Exact first global-time disagreement of any two singleton columns

Rule30PrizeKit's `Rule30ColumnSeparation` (revision `b388c9f`) distinguishes
all distinct columns by time `max |p| |q| + 18`. Combining first arrival
with the exact mirror cutoff gives the first distinguishing time itself.
-/

namespace W51.ColumnDeadline

open W51.MirrorFirst

/-- The mirror cutoff as a directly computable function of the radius. -/
def mirrorAge (m : ℕ) : ℕ :=
  if m%2 ≠ 0 then 1 else if m%4 ≠ 0 then 3 else if m%8 ≠ 0 then 4
  else if m%16 ≠ 0 then 6 else if m%32 ≠ 0 then 7 else if m%64 ≠ 0 then 9
  else if m%128 ≠ 0 then 15 else if m%256 ≠ 0 then 16 else 18

private theorem calibrated (k a : ℕ) : mirrorAge (2^k*(2*a+1)) = age k := by
  by_cases small : k < 8
  · interval_cases k <;> norm_num [mirrorAge, age] <;> split_ifs <;> omega
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ k by omega)
    have scale : 2^(8+v)*(2*a+1) = 256*(2^v*(2*a+1)) := by rw [pow_add]; ring
    rw [scale]
    have lhs : mirrorAge (256*(2^v*(2*a+1)))=18 := by
      unfold mirrorAge
      repeat (rw [if_neg (by omega)])
    have rhs : age (8+v)=18 := by
      unfold age
      repeat (rw [if_neg (by omega)])
    exact lhs.trans rhs.symm

private theorem mirror_record (m r : ℕ) (positive : 0 < m) (bound : r ≤ mirrorAge m) :
    (Rule30.state (m+r) (-(m : ℤ)) = Rule30.state (m+r) (m : ℤ) ↔ r < mirrorAge m) := by
  obtain ⟨k, a, form, record⟩ := every_distance m positive
  have cut : mirrorAge m = age k := by rw [form, calibrated]
  simpa only [cut] using record r (by omega)

private theorem white_before (t : ℕ) (p : ℤ) (early : t < p.natAbs) :
    Rule30.state t p = false := by
  cases p with
  | ofNat n =>
    change t < n at early
    exact W51.TwoFronts.right_exterior t _ (by change (t : ℤ)<(n : ℤ); omega)
  | negSucc n =>
    change t < n+1 at early
    exact W51.Rule30Strip.left_exterior t _ (by omega)

private theorem first_black (p : ℤ) : Rule30.state p.natAbs p = true := by
  cases p with
  | ofNat n => exact W51.TwoFronts.right_edge n
  | negSucc n => exact W51.Rule30Strip.left_edge (n+1)

private theorem nearer (p q : ℤ) (t : ℕ) (near : p.natAbs < q.natAbs)
    (bound : t ≤ p.natAbs) :
    (Rule30.state t p = Rule30.state t q ↔ t < p.natAbs) := by
  have far := white_before t q (by omega)
  rcases lt_or_eq_of_le bound with h | rfl
  · exact iff_of_true ((white_before t p h).trans far.symm) h
  · simp [first_black, far]

private theorem global_mirror (m t : ℕ) (positive : 0 < m) (bound : t ≤ m+mirrorAge m) :
    (Rule30.state t (-(m : ℤ)) = Rule30.state t (m : ℤ) ↔ t < m+mirrorAge m) := by
  by_cases before : t < m
  · have left := white_before t (-(m : ℤ)) (by simpa using before)
    have right := white_before t (m : ℤ) (by simpa using before)
    exact iff_of_true (left.trans right.symm) (by omega)
  · have seen := mirror_record m (t-m) positive (by omega)
    rwa [show m+(t-m)=t by omega, show (t-m < mirrorAge m) ↔ t < m+mirrorAge m by omega] at seen

private theorem opposite {p q : ℤ} (different : p ≠ q) (same : p.natAbs = q.natAbs) :
    ∃ m : ℕ, 0 < m ∧ p.natAbs = m ∧
      ((p = -(m : ℤ) ∧ q = (m : ℤ)) ∨ (p = (m : ℤ) ∧ q = -(m : ℤ))) := by
  cases p with
  | ofNat a =>
    cases q with
    | ofNat b =>
      change a = b at same
      subst b
      exact False.elim (different rfl)
    | negSucc b =>
      change a = b+1 at same
      subst a
      exact ⟨b+1, by omega, rfl, Or.inr ⟨rfl, rfl⟩⟩
  | negSucc a =>
    cases q with
    | ofNat b =>
      change a+1 = b at same
      subst b
      exact ⟨a+1, by omega, rfl, Or.inl ⟨rfl, rfl⟩⟩
    | negSucc b =>
      change a+1 = b+1 at same
      have eq : a = b := by omega
      subst b
      exact False.elim (different rfl)

/-- Least global time when the two distinct columns disagree. -/
def firstTime (p q : ℤ) : ℕ :=
  if p.natAbs = q.natAbs then p.natAbs + mirrorAge p.natAbs else min p.natAbs q.natAbs

theorem exact_first_time (p q : ℤ) (different : p ≠ q) (t : ℕ) (bound : t ≤ firstTime p q) :
    (Rule30.state t p = Rule30.state t q ↔ t < firstTime p q) := by
  by_cases same : p.natAbs = q.natAbs
  · obtain ⟨m, positive, radius, forms⟩ := opposite different same
    rw [firstTime, if_pos same, radius] at bound ⊢
    obtain ⟨left, right⟩ | ⟨right, left⟩ := forms
    · rw [left, right]
      exact global_mirror m t positive bound
    · rw [right, left]
      exact eq_comm.trans (global_mirror m t positive bound)
  · rcases lt_or_gt_of_ne same with near | near
    · rw [firstTime, if_neg same, Nat.min_eq_left (Nat.le_of_lt near)] at bound ⊢
      exact nearer p q t near bound
    · rw [firstTime, if_neg same, Nat.min_eq_right (Nat.le_of_lt near)] at bound ⊢
      exact eq_comm.trans (nearer q p t near bound)

/-- The eastern mirror is black at the first difference in the three residue
classes 8, 16 and 24 modulo 32. -/
def eastBlack (m : ℕ) : Bool := decide (m % 8 = 0 ∧ m % 32 ≠ 0)

theorem eastBlack_residues (m : ℕ) :
    eastBlack m = true ↔ m%32 = 8 ∨ m%32 = 16 ∨ m%32 = 24 := by
  simp only [eastBlack, decide_eq_true_eq]
  omega

private theorem eastBlack_factor (k a : ℕ) :
    eastBlack (2^k*(2*a+1)) = decide (k = 3 ∨ k = 4) := by
  by_cases small : k < 5
  · interval_cases k <;> norm_num [eastBlack] <;> omega
  · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ k by omega)
    have scaled : 2^(5+v)*(2*a+1) = 32*(2^v*(2*a+1)) := by rw [pow_add]; ring
    rw [scaled]
    simp [eastBlack, show 5+v ≠ 3 by omega, show 5+v ≠ 4 by omega]

/-- For every positive mirror radius this gives both colors at the exact
first distinguishing time. -/
theorem mirror_colors (m : ℕ) (positive : 0 < m) :
    Rule30.state (m+mirrorAge m) (m : ℤ) = eastBlack m ∧
      Rule30.state (m+mirrorAge m) (-(m : ℤ)) = !eastBlack m := by
  obtain ⟨k, a, rfl, _⟩ := every_distance m positive
  rw [calibrated, eastBlack_factor]
  exact colors k a

/-- For unequal radii the nearer column is black at the first difference. -/
theorem nearer_black (p q : ℤ) (near : p.natAbs < q.natAbs) :
    Rule30.state (firstTime p q) p = true ∧ Rule30.state (firstTime p q) q = false := by
  rw [firstTime, if_neg (Nat.ne_of_lt near), Nat.min_eq_left (Nat.le_of_lt near)]
  exact ⟨first_black p, white_before _ q near⟩

end W51.ColumnDeadline
