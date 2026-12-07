import Core

namespace A257926Finite.Legendre

theorem good_prime {d p : ℕ} (hp : p.Prime) : Good d p ↔ d < p := by
  constructor
  · intro h
    exact h p hp (dvd_refl p)
  · intro hd q hq hqp
    have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    simpa [e] using hd

/-- Above the square-root cutoff, only one and the larger primes survive. -/
theorem good_at_cut {x d m : ℕ} (hm : 0 < m) (hle : m ≤ x)
    (hcut : ∀ q : ℕ, q.Prime → d < q → x < q ^ 2) :
    Good d m ↔ m = 1 ∨ m.Prime ∧ d < m := by
  constructor
  · intro hg
    by_cases h1 : m = 1
    · exact Or.inl h1
    · right
      have hp : m.Prime := by
        by_contra hn
        have hq := Nat.minFac_prime h1
        have hs := hcut m.minFac hq (hg m.minFac hq (Nat.minFac_dvd m))
        have hl := Nat.minFac_sq_le_self hm hn
        omega
      exact ⟨hp, (good_prime hp).mp hg⟩
  · rintro (rfl | ⟨hp, hd⟩)
    · exact good_one d
    · exact (good_prime hp).mpr hd

theorem phi_cut {x d : ℕ} (hx : 0 < x) (hd : d ≤ x)
    (hcut : ∀ q : ℕ, q.Prime → d < q → x < q ^ 2) :
    phi x d + d.primeCounting = x.primeCounting + 1 := by
  classical
  have eqs : roughSet x d ∪ d.primesLE = insert 1 x.primesLE := by
    ext m
    simp only [Finset.mem_union, Finset.mem_insert, Nat.mem_primesLE]
    constructor
    · rintro (hm | ⟨hmd, hp⟩)
      · obtain ⟨hm1, hmx, hg⟩ := mem_rough.mp hm
        rcases (good_at_cut hm1 hmx hcut).mp hg with h1 | ⟨hp, _⟩
        · exact Or.inl h1
        · exact Or.inr ⟨hmx, hp⟩
      · exact Or.inr ⟨hmd.trans hd, hp⟩
    · rintro (rfl | ⟨hmx, hp⟩)
      · exact Or.inl (mem_rough.mpr ⟨by decide, hx, good_one d⟩)
      · by_cases hmd : m ≤ d
        · exact Or.inr ⟨hmd, hp⟩
        · exact Or.inl (mem_rough.mpr ⟨hp.pos, hmx, (good_prime hp).mpr (by omega)⟩)
  have disj : Disjoint (roughSet x d) d.primesLE := by
    refine Finset.disjoint_left.mpr ?_
    intro m hm hp
    obtain ⟨hmd, hprime⟩ := Nat.mem_primesLE.mp hp
    have hdm := (good_prime hprime).mp (mem_rough.mp hm).2.2
    omega
  have h1 : 1 ∉ x.primesLE := by
    intro hm
    exact Nat.not_prime_one (Nat.mem_primesLE.mp hm).2
  have hc := congrArg Finset.card eqs
  rw [Finset.card_union_of_disjoint disj, Finset.card_insert_of_notMem h1,
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc
  exact hc

theorem phi_of_le {x d : ℕ} (hx : 0 < x) (hxd : x ≤ d) : phi x d = 1 := by
  classical
  have eqs : roughSet x d = {1} := by
    ext m
    rw [Finset.mem_singleton]
    constructor
    · intro hm
      obtain ⟨hm1, hmx, hg⟩ := mem_rough.mp hm
      by_contra hn
      have hp := Nat.minFac_prime hn
      have hl := hg m.minFac hp (Nat.minFac_dvd m)
      have hm := Nat.minFac_le hm1
      omega
    · rintro rfl
      exact mem_rough.mpr ⟨by decide, hx, good_one d⟩
  unfold phi
  rw [eqs, Finset.card_singleton]

@[simp] theorem phi_zero (d : ℕ) : phi 0 d = 0 := by
  classical
  simp [phi, roughSet]

end A257926Finite.Legendre
