import Mathlib

namespace A257926Finite.Legendre

/-- No prime at most `d` divides `m`. The number one survives every sieve. -/
def Good (d m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ m → d < q

noncomputable def roughSet (x d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 x).filter (Good d)

noncomputable def phi (x d : ℕ) : ℕ := (roughSet x d).card

theorem mem_rough {x d m : ℕ} :
    m ∈ roughSet x d ↔ 1 ≤ m ∧ m ≤ x ∧ Good d m := by
  classical
  simp [roughSet, and_assoc]

theorem good_one (d : ℕ) : Good d 1 := by
  intro q hq hd
  have h := Nat.dvd_one.mp hd
  exact False.elim (hq.ne_one h)

theorem good_mul {d p j : ℕ} (hp : p.Prime) (hdp : d < p) :
    Good d (j * p) ↔ Good d j := by
  constructor
  · intro h q hq hd
    exact h q hq (dvd_mul_of_dvd_left hd p)
  · intro h q hq hd
    rcases hq.dvd_mul.mp hd with hj | hqp
    · exact h q hq hj
    · have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      simpa [he] using hdp

/-- The cutoff `p` is the very next prime following `d`. -/
structure Next (d p : ℕ) : Prop where
  lt : d < p
  prime : p.Prime
  minimal : ∀ q : ℕ, q.Prime → d < q → p ≤ q

theorem good_next {d p m : ℕ} (h : Next d p) :
    Good p m ↔ Good d m ∧ ¬p ∣ m := by
  constructor
  · intro hm
    exact ⟨fun q hq hd => lt_trans h.lt (hm q hq hd),
      fun hd => (Nat.lt_irrefl p) (hm p h.prime hd)⟩
  · rintro ⟨hm, hn⟩ q hq hd
    have hl := h.minimal q hq (hm q hq hd)
    exact lt_of_le_of_ne hl (by rintro rfl; exact hn hd)

/-- Legendre's elementary recurrence, including the contribution from one. -/
theorem phi_step {d p : ℕ} (h : Next d p) (x : ℕ) :
    phi x d = phi x p + phi (x / p) d := by
  classical
  let B := (roughSet (x / p) d).image (fun j : ℕ => j * p)
  have eqs : roughSet x d = roughSet x p ∪ B := by
    ext m
    constructor
    · intro hm
      obtain ⟨hm1, hmx, hmd⟩ := mem_rough.mp hm
      by_cases hd : p ∣ m
      · apply Finset.mem_union_right
        rcases hd with ⟨j, rfl⟩
        apply Finset.mem_image.mpr
        refine ⟨j, mem_rough.mpr ⟨?_, ?_, ?_⟩, Nat.mul_comm _ _⟩
        · by_contra! hn
          have : j = 0 := by omega
          simp [this] at hm1
        · apply (Nat.le_div_iff_mul_le h.prime.pos).mpr
          simpa [Nat.mul_comm] using hmx
        · apply (good_mul h.prime h.lt).mp
          simpa [Nat.mul_comm] using hmd
      · exact Finset.mem_union_left B (mem_rough.mpr
          ⟨hm1, hmx, (good_next h).mpr ⟨hmd, hd⟩⟩)
    · intro hm
      rcases Finset.mem_union.mp hm with hp | hb
      · obtain ⟨hm1, hmx, hmp⟩ := mem_rough.mp hp
        exact mem_rough.mpr ⟨hm1, hmx, ((good_next h).mp hmp).1⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hj1, hjx, hjd⟩ := mem_rough.mp hj
        exact mem_rough.mpr ⟨Nat.mul_pos hj1 h.prime.pos,
          (Nat.le_div_iff_mul_le h.prime.pos).mp hjx,
          (good_mul h.prime h.lt).mpr hjd⟩
  have disj : Disjoint (roughSet x p) B := by
    refine Finset.disjoint_left.mpr ?_
    intro m hm hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact ((good_next h).mp (mem_rough.mp hm).2.2).2 (dvd_mul_left p j)
  unfold phi
  rw [eqs, Finset.card_union_of_disjoint disj]
  congr 1
  exact Finset.card_image_of_injective _ (fun a b hab =>
    Nat.eq_of_mul_eq_mul_right h.prime.pos hab)

end A257926Finite.Legendre
