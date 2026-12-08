module
prelude
public import Lean
public section

namespace OMA.Erdos142.PuncturedInterval

/-- No nonconstant four-term progression of chosen indices in the half-open interval. -/
def Free (chosen : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 3*d < n →
    chosen a = true → chosen (a+d) = true → chosen (a+2*d) = true →
    chosen (a+3*d) = true → False

/-- Reject an insertion precisely when it completes a progression with earlier choices. -/
def allowed (prior : List Nat) (i : Nat) : Bool :=
  (List.range (i / 3 + 1)).all fun d =>
    d == 0 || !(prior.contains (i-d) && prior.contains (i-2*d) && prior.contains (i-3*d))

theorem allowed_of_free {chosen : Nat → Bool} {n i : Nat} {prior : List Nat}
    (h : Free chosen n) (hi : i < n) (hchoose : chosen i = true)
    (hp : ∀ y ∈ prior, chosen y = true) : allowed prior i = true := by
  unfold allowed
  apply List.all_eq_true.mpr
  intro d hd
  have hbound := List.mem_range.mp hd
  by_cases zero : d = 0
  · simp [zero]
  · simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_imp]
    right
    intro hpair
    have pair : i-d ∈ prior ∧ i-2*d ∈ prior := by
      simpa only [Bool.and_eq_true, List.contains_iff_mem] using hpair
    apply Bool.eq_false_iff.mpr
    intro hd3
    have dp : 0 < d := by omega
    have endp : i-3*d+3*d = i := by omega
    have mid1 : i-3*d+d = i-2*d := by omega
    have mid2 : i-3*d+2*d = i-d := by omega
    apply h (i-3*d) d dp (by omega) (hp _ (List.contains_iff_mem.mp hd3))
    · rw [mid1]; exact hp _ pair.2
    · rw [mid2]; exact hp _ pair.1
    · rw [endp]; exact hchoose

def count (chosen : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | left+1 => (if chosen i then 1 else 0) + count chosen (i+1) left

theorem count_append (chosen : Nat → Bool) (start width tail : Nat) :
    count chosen start (width + tail) =
      count chosen start width + count chosen (start + width) tail := by
  induction width generalizing start with
  | zero => simp [count]
  | succ width ih =>
    rw [Nat.succ_add, count, count, ih]
    simp only [Nat.add_assoc, Nat.add_comm 1 width]


/-- Occupancy along an explicit list of physical board sites. -/
def marked (s : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if s x then 1 else 0) + marked s xs

def sites (a : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => a :: sites (a+1) n

theorem marked_le_length (s : Nat → Bool) (xs : List Nat) :
    marked s xs ≤ xs.length := by
  induction xs with
  | nil => simp [marked]
  | cons x xs ih =>
    cases h : s x <;> simp [marked, h] <;> omega

theorem marked_sites (s : Nat → Bool) (a n : Nat) :
    marked s (sites a n) = count s a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [sites, marked, count, ih]

theorem sites_inside (a n : Nat) {x : Nat} (hx : x ∈ sites a n) :
    a ≤ x ∧ x < a+n := by
  induction n generalizing a with
  | zero => simp [sites] at hx
  | succ n ih =>
    rcases List.mem_cons.mp hx with first | later
    · omega
    · have step := ih (a+1) later
      omega

theorem marked_append (s : Nat → Bool) (xs ys : List Nat) :
    marked s (xs++ys) = marked s xs + marked s ys := by
  induction xs with
  | nil => simp [marked]
  | cons x xs ih => simp only [List.cons_append, marked, ih, Nat.add_assoc]

/-- Words whose omission follows directly from one AP with the fixed choices. -/
theorem filter_preserves_count {s : Nat → Bool} {n : Nat} (free : Free s n)
    (xs fixedSites : List Nat) (within : ∀ x ∈ xs, x < n)
    (held : ∀ x ∈ fixedSites, s x = true) :
    marked s (xs.filter (allowed fixedSites)) = marked s xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => within y (by simp [hy]))
    by_cases yes : allowed fixedSites x = true
    · simp [List.filter_cons, yes, marked, tail]
    · have off : s x = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        exact yes (allowed_of_free free (within x (by simp)) on held)
      simp [List.filter_cons, yes, marked, off, tail]

/-- Test whether enough further sites can be selected from the punctured region. -/
def reaches : List Nat → List Nat → Nat → Bool
  | _, _, 0 => true
  | [], _, _+1 => false
  | x :: xs, prior, need+1 =>
    decide (need+1 ≤ xs.length+1) &&
      (reaches xs prior (need+1) || (allowed prior x && reaches xs (x::prior) need))

theorem reaches_of_enough {s : Nat → Bool} {n : Nat} (free : Free s n)
    (xs prior : List Nat) (need : Nat)
    (within : ∀ x ∈ xs, x < n) (held : ∀ x ∈ prior, s x = true)
    (enough : need ≤ marked s xs) : reaches xs prior need = true := by
  induction xs generalizing prior need with
  | nil =>
    cases need with
    | zero => rfl
    | succ k => simp [marked] at enough
  | cons x xs ih =>
    cases need with
    | zero => rfl
    | succ k =>
      have cap := Nat.le_trans enough (marked_le_length s (x::xs))
      have feasible : k+1 ≤ xs.length+1 := by simpa using cap
      have inside : ∀ y ∈ xs, y<n := fun y hy => within y (by simp [hy])
      simp only [reaches, feasible, decide_true, Bool.true_and, Bool.or_eq_true_iff,
        Bool.and_eq_true_iff]
      cases hc : s x with
      | false =>
        apply Or.inl
        apply ih prior (k+1) inside held
        simpa [marked, hc] using enough
      | true =>
        apply Or.inr
        refine ⟨allowed_of_free free (within x (by simp)) hc held, ?_⟩
        apply ih (x::prior) k inside
        · intro y hy
          rcases List.mem_cons.mp hy with eq | inTail
          · simpa [eq] using hc
          · exact held y inTail
        · simp [marked, hc] at enough
          omega

/-- A certified interval of length `len` leaves only two explicit complementary lists.
If the small exact search excludes one more occupied site in those lists, the
entire right-half bound follows. -/
theorem punctured_bound {s : Nat → Bool} {N : Nat} (free : Free s N)
    (start pre len post cap limit : Nat) (prior : List Nat)
    (within : start+pre+len+post ≤ N) (held : ∀ x ∈ prior, s x = true)
    (interval : count s (start+pre) len ≤ cap)
    (tested : reaches (((sites start pre) ++ sites (start+pre+len) post).filter (allowed prior))
      prior (limit+1) = false) :
    count s start (pre+len+post) ≤ cap+limit := by
  let outside := sites start pre ++ sites (start+pre+len) post
  have inside : ∀ x ∈ outside, x < N := by
    intro x hx
    rcases List.mem_append.mp hx with earlier | later
    · have h := sites_inside start pre earlier
      omega
    · have h := sites_inside (start+pre+len) post later
      omega
  have outer : marked s outside ≤ limit := by
    by_cases small : marked s outside ≤ limit
    · exact small
    · have large : limit+1 ≤ marked s (outside.filter (allowed prior)) := by
        rw [filter_preserves_count free outside prior inside held]
        omega
      have retained : ∀ x ∈ outside.filter (allowed prior), x < N :=
        fun x hx => inside x (List.mem_filter.mp hx).1
      have collision := reaches_of_enough free _ prior (limit+1) retained held large
      change reaches (outside.filter (allowed prior)) prior (limit+1) = false at tested
      rw [tested] at collision
      contradiction
  simp only [outside, marked_append, marked_sites] at outer
  rw [count_append s start (pre+len) post, count_append s start pre len]
  simpa only [Nat.add_assoc] using (show count s start pre +
      count s (start+pre) len + count s (start+(pre+len)) post ≤ cap+limit by
    rw [←Nat.add_assoc start pre len]
    omega)

end OMA.Erdos142.PuncturedInterval

#print axioms OMA.Erdos142.PuncturedInterval.reaches_of_enough
#print axioms OMA.Erdos142.PuncturedInterval.punctured_bound
