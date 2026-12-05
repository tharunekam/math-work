import IntervalSearch

namespace FourTermInterval.Packing

/-- At a leaf the omitted positions and disjoint residual progressions
each require a distinct unchosen point. A split records both values of one bit. -/
inductive Certificate where
  | split (i : Nat) (on off : Certificate)
  | conflict (a d : Nat)
  | packing (rows : List (Nat × Nat))

def terms (a d : Nat) := [a, a+d, a+2*d, a+3*d]

def valid (n : Nat) (row : Nat × Nat) :=
  decide (0 < row.2 ∧ row.1 + 3*row.2 < n)

def groups (yes no : List Nat) (rows : List (Nat × Nat)) : List (List Nat) :=
  no.map (fun x => [x]) ++ rows.map (fun (a,d) => (terms a d).filter (!yes.contains ·))

def check (n b : Nat) : Certificate → List Nat → List Nat → Bool
  | .split i on off, yes, no =>
    decide (i < n) && check n b on (i::yes) no && check n b off yes (i::no)
  | .conflict a d, yes, _ =>
    valid n (a,d) && (terms a d).all yes.contains
  | .packing rows, yes, no =>
    decide (n ≤ b + no.length + rows.length) && rows.all (valid n) &&
      decide (groups yes no rows).flatten.Nodup

private theorem holes_and_count (s : Nat → Bool) (i n : Nat) :
    count s i n + ((List.range' i n).filter (!s ·)).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have h := ih (i+1)
    cases e : s i <;> simp [count, List.range'_succ, e] <;> omega

private theorem choose_holes (good : Nat → Prop) (gs : List (List Nat))
    (distinct : gs.flatten.Nodup) (each : ∀ g ∈ gs, ∃ x ∈ g, good x) :
    ∃ xs : List Nat, xs.length = gs.length ∧ xs.Nodup ∧
      ∀ x ∈ xs, x ∈ gs.flatten ∧ good x := by
  induction gs with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons g gs ih =>
    obtain ⟨x, hx, hg⟩ := each g (by simp)
    obtain ⟨_, htail, hdis⟩ := List.nodup_append.mp distinct
    obtain ⟨xs, hlen, hnodup, hmem⟩ :=
      ih htail (fun g' hm => each g' (List.mem_cons_of_mem _ hm))
    refine ⟨x :: xs, by simp [hlen], List.nodup_cons.mpr ⟨?_, hnodup⟩, ?_⟩
    · intro h
      exact hdis x hx x (hmem x h).1 rfl
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · exact ⟨List.mem_append_left _ hx, hg⟩
      · exact ⟨List.mem_append_right _ (hmem y hm).1, (hmem y hm).2⟩

private theorem missing_term {s : Nat → Bool} {n a d : Nat} (free : Free s n)
    (h : valid n (a,d) = true) : ∃ x ∈ terms a d, x < n ∧ s x = false := by
  obtain ⟨hd, hl⟩ : 0 < d ∧ a+3*d < n := of_decide_eq_true h
  cases e0 : s a with
  | false => exact ⟨a, by simp [terms], by omega, e0⟩
  | true =>
    cases e1 : s (a+d) with
    | false => exact ⟨a+d, by simp [terms], by omega, e1⟩
    | true =>
      cases e2 : s (a+2*d) with
      | false => exact ⟨a+2*d, by simp [terms], by omega, e2⟩
      | true =>
        cases e3 : s (a+3*d) with
        | false => exact ⟨a+3*d, by simp [terms], hl, e3⟩
        | true => exact False.elim (free a d hd hl e0 e1 e2 e3)

theorem sound {n b : Nat} {s : Nat → Bool} (free : Free s n) (t : Certificate)
    (yes no : List Nat) (hy : ∀ x ∈ yes, s x = true)
    (hn : ∀ x ∈ no, x < n ∧ s x = false)
    (h : check n b t yes no = true) : count s 0 n ≤ b := by
  induction t generalizing yes no with
  | split i on off ion ioff =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    cases e : s i with
    | true => exact ion (i::yes) no (by simpa [e] using hy) hn h.1.2
    | false => exact ioff yes (i::no) hy (by simpa [e, h.1.1] using hn) h.2
  | conflict a d =>
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨hv, hall⟩ := h
    obtain ⟨x, hm, _, hx⟩ := missing_term free hv
    have inYes := List.contains_iff_mem.mp (List.all_eq_true.mp hall x hm)
    exact Bool.noConfusion ((hy x inYes).symm.trans hx)
  | packing rows =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hsize, hvalid⟩, hdis⟩ := h
    obtain ⟨xs, hlen, hnodup, hmem⟩ := choose_holes
      (fun x => x < n ∧ s x = false) (groups yes no rows) hdis (by
        intro g hg
        rcases List.mem_append.mp hg with he | he
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
          exact ⟨x, by simp, hn x hx⟩
        · obtain ⟨⟨a,d⟩, hr, rfl⟩ := List.mem_map.mp he
          obtain ⟨x, hm, hlt, hx⟩ := missing_term free (List.all_eq_true.mp hvalid (a,d) hr)
          have hno : x ∉ yes := fun hxy => Bool.noConfusion ((hy x hxy).symm.trans hx)
          exact ⟨x, by simpa [hno] using hm, hlt, hx⟩)
    have sub : xs ⊆ (List.range' 0 n).filter (!s ·) := by
      intro x hx
      obtain ⟨_, hi, hs⟩ := hmem x hx
      simp [hi, hs]
    have le := hnodup.length_le_of_subset sub
    have total := holes_and_count s 0 n
    simp [groups] at hlen
    omega

theorem upper {n b : Nat} (t : Certificate) (verified : check n b t [] [] = true)
    {s : Nat → Bool} (free : Free s n) : count s 0 n ≤ b :=
  sound free t [] [] (by simp) (by simp) verified

end FourTermInterval.Packing
