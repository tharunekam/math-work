import Lean

namespace FleetHelpers.SignedNineteenDeficits

def total (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: xs => f a + total f xs

theorem total_mono (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) : total f xs ≤ total g xs := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun b hb => h b (by simp [hb]))
    simp only [total]
    omega

theorem total_add (xs : List α) (f g : α → Nat) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [total, ih] <;> omega

theorem total_one (xs : List α) : total (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [total, ih, Nat.add_comm]

def tight (d : α → Nat) (x : α) : Nat := if d x = 0 then 1 else 0

theorem tight_lower (xs : List α) (d : α → Nat) :
    xs.length ≤ total (tight d) xs + total d xs := by
  rw [← total_add, ← total_one xs]
  apply total_mono
  intro x _
  by_cases h : d x = 0 <;> simp [tight, h] <;> omega

theorem total_zero (xs : List α) (f : α → Nat) (h : ∀ x ∈ xs, f x = 0) :
    total f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx := ih (fun b hb => h b (by simp [hb]))
    simp [total, ha, hx]

theorem singleton_mass [DecidableEq α] (xs : List α) (hn : xs.Nodup) (x : α) :
    total (fun y => if y = x then 1 else 0) xs ≤ 1 := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have hp := List.nodup_cons.mp hn
    by_cases h : a = x
    · subst a
      have hz : total (fun y => if y = x then 1 else 0) xs = 0 :=
        total_zero xs _ (by intro y hy; by_cases e : y = x; subst y; exact False.elim (hp.1 hy); simp [e])
      simp [total, hz]
    · simpa [total, h] using ih hp.2

theorem pair_deficit_obstruction [DecidableEq α] (xs : List α) (hn : xs.Nodup)
    (d : α → Nat) (D : α → α → Nat)
    (length19 : xs.length = 19) (singleBudget : total d xs ≤ 10)
    (doubleBudget : ∀ x ∈ xs, d x = 0 → total (D x) xs ≤ 6)
    (pairCost : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → d x = 0 → d y = 0 → 1 ≤ D x y) :
    False := by
  have lower := tight_lower xs d
  have ht : 9 ≤ total (tight d) xs := by omega
  by_cases h : ∃ x ∈ xs, d x = 0
  · obtain ⟨x, hx, dz⟩ := h
    let same := fun y : α => if y = x then 1 else 0
    have hh : total (tight d) xs ≤ total (fun y => same y + D x y) xs := by
      apply total_mono
      intro y hy
      by_cases he : y = x
      · subst y; simp [same, tight, dz]
      · by_cases dy : d y = 0
        · have hpos := pairCost x hx y hy (Ne.symm he) dz dy
          simpa [same, tight, he, dy] using hpos
        · simp [tight, dy]
    rw [total_add] at hh
    have hm : total same xs ≤ 1 := singleton_mass xs hn x
    have hb := doubleBudget x hx dz
    omega
  · have hz : total (tight d) xs = 0 := total_zero xs _ (by
      intro x hx
      have dn : d x ≠ 0 := fun h0 => h ⟨x, hx, h0⟩
      simp [tight, dn])
    omega

theorem thirty_three_holes (hi hj shared kept : Nat)
    (h1 : hi = 4) (h2 : hj = 4) (hcount : kept + hi + hj = 41 + shared) :
    33 ≤ kept := by omega

theorem lower_double_deficit (score holes : Int) (upper : score ≤ 372)
    (maxHoles : score = 372 → holes ≤ 32) (kept : 33 ≤ holes) :
    1 ≤ 372 - score := by omega

/-- Rank-nine blank inequality on an eighteen-point deletion.  The four
counts are incoming arcs from the full rows of lengths five through eight. -/
theorem non_tight_five (i j k p : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (parity : 2*p = 227 - 4*i - 5*j - 6*k)
    (blank : 32819 + 1276*i ≤ 2805*j + 7390*k) : 11 ≤ j + 2*k := by
  have parity' : (j + 2*k) % 2 = 1 := by omega
  have positive : 1 ≤ j := by omega
  by_cases h : 11 ≤ j + 2*k
  · exact h
  · have bound : j + 2*k ≤ 9 := by omega
    omega

theorem non_tight_six (i j k p : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (parity : 2*p = 222 - 4*i - 5*j - 6*k)
    (blank : 30014 + 1276*i ≤ 2805*j + 7390*k) : 10 ≤ j + 2*k := by
  have parity' : (j + 2*k) % 2 = 0 := by omega
  by_cases h : 10 ≤ j + 2*k
  · exact h
  · have bound : j + 2*k ≤ 8 := by omega
    omega

theorem non_tight_seven (i j k p : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (parity : 2*p = 216 - 4*i - 5*j - 6*k)
    (blank : 22624 + 1276*i ≤ 2805*j + 7390*k) : 8 ≤ j + 2*k := by
  have parity' : (j + 2*k) % 2 = 0 := by omega
  by_cases h : 8 ≤ j + 2*k
  · exact h
  · have bound : j + 2*k ≤ 6 := by omega
    omega

theorem aggregate_impossible (j k u deficit : Int)
    (hj : j = 30) (hk : k = 77) (hu : u = 8) (hd : deficit = 10)
    (localSum : 2*7 + 5*6 + 11*4 + 10 ≤ j+2*k-6*u-4*deficit) : False := by
  omega

end FleetHelpers.SignedNineteenDeficits
