import Init

namespace BranchReverseDecoder

/-- The last multiplier is at the head. The empty path has zero deficit. -/
def defect : List Nat → Nat
  | [] => 0
  | m :: ms => m * defect ms + 1

/-- The possible last multipliers divide both the full multiplier and the
deficit minus one. Every edge multiplier is even and at least two. -/
def candidates (total loss : Nat) : List Nat :=
  let g := Nat.gcd total (loss - 1)
  (List.range (g + 1)).filter fun m => decide (2 ≤ m ∧ 2 ∣ m ∧ m ∣ g)

/-- Decode paths of length at most fuel. Once the deficit drops to one,
only a single remaining edge is possible. -/
def decode : Nat → Nat → Nat → List (List Nat)
  | 0, total, loss => if total = 1 ∧ loss = 0 then [[]] else []
  | fuel + 1, total, loss =>
    if loss = 0 then
      if total = 1 then [[]] else []
    else if loss = 1 then
      if 2 ≤ total ∧ 2 ∣ total then [[total]] else []
    else
      (candidates total loss).flatMap fun m =>
        (decode fuel (total / m) ((loss - 1) / m)).map (m :: ·)

private theorem prod_pos_of_good (ms : List Nat) (h : ∀ m ∈ ms, 2 ≤ m ∧ 2 ∣ m) :
    0 < ms.prod := by
  induction ms with
  | nil => decide
  | cons m ms ih =>
    have hm := (h m (by simp)).1
    exact Nat.mul_pos (by omega) (ih (fun a ha => h a (by simp [ha])))

theorem decode_complete (word : List Nat) (fuel : Nat) (hlen : word.length ≤ fuel)
    (hgood : ∀ m ∈ word, 2 ≤ m ∧ 2 ∣ m) :
    word ∈ decode fuel word.prod (defect word) := by
  induction word generalizing fuel with
  | nil => cases fuel <;> simp [decode, defect]
  | cons m ms ih =>
    have hm := hgood m (by simp)
    have hmpos : 0 < m := by omega
    have htail : ∀ a ∈ ms, 2 ≤ a ∧ 2 ∣ a := fun a ha => hgood a (by simp [ha])
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      have hlen' : ms.length ≤ fuel := by simpa using hlen
      cases ms with
      | nil => simp [decode, defect, hm]
      | cons a as =>
        let tail := a :: as
        have hD : 0 < defect tail := by simp [tail, defect]
        have hMD := Nat.mul_pos hmpos hD
        have h0 : m * defect tail + 1 ≠ 0 := by omega
        have h1 : m * defect tail + 1 ≠ 1 := by omega
        have hprod := prod_pos_of_good tail htail
        have hdiv : m ∣ Nat.gcd (m * tail.prod) (m * defect tail) :=
          Nat.dvd_gcd (Nat.dvd_mul_right m _) (Nat.dvd_mul_right m _)
        have hpos := Nat.gcd_pos_of_pos_left (m * defect tail) (Nat.mul_pos hmpos hprod)
        have hle := Nat.le_of_dvd hpos hdiv
        change m :: tail ∈ decode (fuel+1) (m * tail.prod) (m * defect tail + 1)
        simp only [decode, if_neg h0, if_neg h1, Nat.add_sub_cancel]
        apply List.mem_flatMap.mpr
        refine ⟨m, ?_, ?_⟩
        · simp only [candidates, Nat.add_sub_cancel, List.mem_filter, List.mem_range,
            decide_eq_true_eq]
          exact ⟨by omega, hm.1, hm.2, hdiv⟩
        · apply List.mem_map.mpr
          refine ⟨tail, ?_, rfl⟩
          simpa [tail, Nat.mul_div_cancel_left _ hmpos] using ih fuel hlen' htail

theorem two_pow_length_dvd_prod (word : List Nat)
    (hgood : ∀ m ∈ word, 2 ≤ m ∧ 2 ∣ m) : 2 ^ word.length ∣ word.prod := by
  induction word with
  | nil => decide
  | cons m ms ih =>
    have hm := (hgood m (by simp)).2
    have hd := ih (fun a ha => hgood a (by simp [ha]))
    simpa [Nat.pow_succ, Nat.mul_comm] using Nat.mul_dvd_mul hm hd

/-- A single nondivisibility test gives a fuel bound uniform over every
factor ordering of a given total multiplier. -/
theorem length_lt_of_pow_not_dvd (word : List Nat) (k : Nat)
    (hgood : ∀ m ∈ word, 2 ≤ m ∧ 2 ∣ m) (h : ¬ 2 ^ k ∣ word.prod) :
    word.length < k := by
  apply Nat.lt_of_not_ge
  intro hlen
  exact h (Nat.dvd_trans (Nat.pow_dvd_pow _ hlen) (two_pow_length_dvd_prod word hgood))

end BranchReverseDecoder
