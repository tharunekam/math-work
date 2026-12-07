import Core

namespace A257926Finite.Legendre

theorem good_iff {d m : ℕ} : Good d m ↔ m = 1 ∨ d + 1 ≤ m.minFac := by
  rw [Nat.le_minFac]
  rfl

instance (d m : ℕ) : Decidable (Good d m) :=
  decidable_of_iff (m = 1 ∨ d + 1 ≤ m.minFac) good_iff.symm

theorem phi_succ (x d : ℕ) :
    phi (x + 1) d = phi x d + if Good d (x + 1) then 1 else 0 := by
  classical
  by_cases h : Good d (x + 1)
  · have he : roughSet (x + 1) d = insert (x + 1) (roughSet x d) := by
      ext m
      simp only [Finset.mem_insert, mem_rough]
      constructor
      · rintro ⟨h1, hle, hg⟩
        by_cases eq : m = x + 1
        · exact Or.inl eq
        · exact Or.inr ⟨h1, by omega, hg⟩
      · rintro (rfl | ⟨h1, hle, hg⟩)
        · exact ⟨by omega, le_rfl, h⟩
        · exact ⟨h1, by omega, hg⟩
    have hn : x + 1 ∉ roughSet x d := by
      intro hm
      have he' := (mem_rough.mp hm).2.1
      omega
    simp [phi, he, h, Finset.card_insert_of_notMem hn]
  · have he : roughSet (x + 1) d = roughSet x d := by
      ext m
      simp only [mem_rough]
      constructor
      · rintro ⟨h1, hle, hg⟩
        have hne : m ≠ x + 1 := by
          intro he
          subst m
          exact h hg
        exact ⟨h1, by omega, hg⟩
      · rintro ⟨h1, hle, hg⟩
        exact ⟨h1, by omega, hg⟩
    simp [phi, he, h]

theorem good_periodic {d w : ℕ} (hw : ∀ q : ℕ, q.Prime → q ≤ d → q ∣ w) (m : ℕ) :
    Good d (m + w) ↔ Good d m := by
  constructor
  · intro hg q hq hd
    by_contra! hle
    exact (not_lt_of_ge hle) (hg q hq (dvd_add hd (hw q hq hle)))
  · intro hg q hq hd
    by_contra! hle
    have hm : q ∣ m := by simpa using Nat.dvd_sub hd (hw q hq hle)
    exact (not_lt_of_ge hle) (hg q hq hm)

theorem phi_shift {d w : ℕ} (hw : ∀ q : ℕ, q.Prime → q ≤ d → q ∣ w) (r : ℕ) :
    phi (r + w) d = phi r d + phi w d := by
  induction r with
  | zero => simp [phi, roughSet]
  | succ r ih =>
    have hs : r + 1 + w = (r + w) + 1 := by omega
    have ht : Good d (r + w + 1) ↔ Good d (r + 1) := by
      rw [← hs]
      exact good_periodic hw _
    have he : (if Good d (r+w+1) then 1 else 0 : ℕ) =
        (if Good d (r+1) then 1 else 0) := by simp only [ht]
    rw [hs, phi_succ (r+w), ih, phi_succ r, he]
    omega

theorem phi_blocks {d w : ℕ} (hw : ∀ q : ℕ, q.Prime → q ≤ d → q ∣ w) (r k : ℕ) :
    phi (r + k * w) d = phi r d + k * phi w d := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, phi_shift hw, ih, Nat.succ_mul, Nat.add_assoc]

theorem wheel_divisors (q : ℕ) (hq : q.Prime) (h : q ≤ 11) : q ∣ 2310 := by
  interval_cases q <;> norm_num at *

end A257926Finite.Legendre
