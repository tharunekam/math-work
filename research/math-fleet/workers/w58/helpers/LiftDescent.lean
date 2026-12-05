import Mathlib

/-!
# Descent through finite families of projected translations

An event at time j uses a label at stage j. Each earlier stage sees a finite
set of possible projected labels. A recurring event cannot reduce the
nonnegative surplus bound of every refinement of its label by a fixed amount.
-/

namespace MathFleet.W58.LiftDescent

private theorem recurring_color {C : Type*} [Fintype C] (P : ℕ → Prop) (color : ℕ → C)
    (h : ∀ b, ∃ j, b ≤ j ∧ P j) :
    ∃ c, ∀ b, ∃ j, b ≤ j ∧ P j ∧ color j = c := by
  classical
  by_contra none
  have cutoffs (c : C) : ∃ b, ∀ j, b ≤ j → P j → color j ≠ c := by
    by_contra! hh
    exact none ⟨c, hh⟩
  choose cut hcut using cutoffs
  obtain ⟨j, hj, hp⟩ := h (Finset.univ.sup cut)
  have hle : cut (color j) ≤ Finset.univ.sup cut :=
    Finset.le_sup (f := cut) (Finset.mem_univ (color j))
  exact hcut (color j) j (hle.trans hj) hp rfl

/-- A fixed positive drop on every refinement of a chosen class forces
eventual absence of high-gain stages. The set of classes may grow arbitrarily
fast with dimension. The maps need compose only in chronological order. -/
theorem eventually_no_gain {C : ℕ → Type*} [∀ m, Fintype (C m)]
    (project : (m j : ℕ) → C j → C m) (tag : (j : ℕ) → C j)
    (cap : (m : ℕ) → C m → ℝ) (high : ℕ → Prop) (eps : ℝ)
    (hpos : 0 < eps) (hlower : ∀ m c, 0 ≤ cap m c)
    (hcomp : ∀ m a j, m ≤ a → a ≤ j → ∀ c,
      project m a (project a j c) = project m j c)
    (hdrop : ∀ m j, m ≤ j → high j → ∀ w : C (j + 1),
      project m (j + 1) w = project m j (tag j) →
      cap (j + 1) w + eps ≤ cap m (project m j (tag j))) :
    ∃ b, ∀ j, b ≤ j → ¬ high j := by
  classical
  let recurs (m : ℕ) (c : C m) : Prop :=
    ∀ b, ∃ j, b ≤ j ∧ high j ∧ project m j (tag j) = c
  have next (m : ℕ) (c : C m) (hc : recurs m c) :
      ∃ a, ∃ w : C a, recurs a w ∧ cap a w + eps ≤ cap m c := by
    obtain ⟨j, hmj, hj, hhit⟩ := hc m
    have recurring : ∀ b, ∃ k, b ≤ k ∧ (high k ∧ project m k (tag k) = c) := hc
    obtain ⟨w, hw⟩ := recurring_color _ (fun k => project (j + 1) k (tag k)) recurring
    obtain ⟨k, hkj, ⟨_, hparent⟩, hchild⟩ := hw (j + 1)
    have hproj : project m (j + 1) w = c := by
      rw [← hchild, hcomp m (j + 1) k (by omega) hkj, hparent]
    refine ⟨j + 1, w, ?_, ?_⟩
    · intro b
      obtain ⟨k', hb, ⟨hh, _⟩, hlabel⟩ := hw b
      exact ⟨k', hb, hh, hlabel⟩
    · have hdec := hdrop m j hmj hj w (hproj.trans hhit.symm)
      rwa [hhit] at hdec
  have ladder (r : ℕ) : ∀ m (c : C m), recurs m c → (r : ℝ) * eps ≤ cap m c := by
    induction r with
    | zero =>
      intro m c _
      simpa using hlower m c
    | succ r ih =>
      intro m c hc
      obtain ⟨a, w, hw, hdec⟩ := next m c hc
      have hprev := ih a w hw
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
  by_contra! h
  obtain ⟨c, hc⟩ := recurring_color high (fun j => project 0 j (tag j)) h
  obtain ⟨r, hr⟩ := exists_nat_gt (cap 0 c / eps)
  exact (not_lt_of_ge (ladder r 0 c hc)) ((div_lt_iff₀ hpos).mp hr)

#print axioms eventually_no_gain

end MathFleet.W58.LiftDescent
