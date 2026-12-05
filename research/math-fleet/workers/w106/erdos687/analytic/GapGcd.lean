import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ModEq

namespace W66.GapGcd

/-- The greatest common divisor of offsets from the least survivor.
The empty set and sets with one element have value zero. -/
def gapGcd (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.gcd (fun b => b - S.min' h) else 0

/-- A row can cover the survivors exactly when its modulus divides their offset GCD. -/
theorem one_row_iff (S : Finset ℕ) (p : ℕ) :
    (∃ r : ℕ, ∀ b ∈ S, b % p = r % p) ↔ p ∣ gapGcd S := by
  by_cases h : S.Nonempty
  · rw [gapGcd, dif_pos h, Finset.dvd_gcd_iff]
    constructor
    · rintro ⟨r, hr⟩ b hb
      exact (Nat.modEq_iff_dvd' (S.min'_le b hb)).1
        ((hr _ (S.min'_mem h)).trans (hr b hb).symm)
    · intro hd
      exact ⟨S.min' h, fun b hb => ((Nat.modEq_iff_dvd' (S.min'_le b hb)).2 (hd b hb)).symm⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he, gapGcd]

/-- If the same remaining sites can be filled using either of two coprime
moduli, every positive separation between them is at least the product.
This restricts last-row switchings even with arbitrary earlier sieve rows. -/
theorem two_completions_force_spacing {S : Finset ℕ} {p q a b : ℕ} (hpq : p.Coprime q)
    (hp : p ∣ gapGcd S) (hq : q ∣ gapGcd S) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    p * q ≤ b - a := by
  obtain ⟨r, hr⟩ := (one_row_iff S p).2 hp
  obtain ⟨s, hs⟩ := (one_row_iff S q).2 hq
  have h1 : p ∣ b - a := (Nat.modEq_iff_dvd' hab.le).1 ((hr a ha).trans (hr b hb).symm)
  have h2 : q ∣ b - a := (Nat.modEq_iff_dvd' hab.le).1 ((hs a ha).trans (hs b hb).symm)
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hab) (hpq.mul_dvd_of_dvd_of_dvd h1 h2)

/-- Remove the row through the specified endpoint. -/
def outside (S : Finset ℕ) (p a : ℕ) : Finset ℕ := S.filter fun b => b % p ≠ a % p

/-- Two final moduli can cover a window exactly when one of two explicit
GCD tests succeeds. Either modulus that covers the anchor has its residue
forced. The other is tested on the surviving sites. -/
theorem two_rows_iff (S : Finset ℕ) (p q a : ℕ) (ha : a ∈ S) :
    (∃ r s : ℕ, ∀ b ∈ S, b % p = r % p ∨ b % q = s % q) ↔
      q ∣ gapGcd (outside S p a) ∨ p ∣ gapGcd (outside S q a) := by
  constructor
  · rintro ⟨r, s, h⟩
    rcases h a ha with hp | hq
    · left
      apply (one_row_iff _ _).1
      refine ⟨s, fun b hb => ?_⟩
      obtain ⟨hs, hne⟩ := Finset.mem_filter.mp hb
      exact (h b hs).resolve_left fun e => hne (e.trans hp.symm)
    · right
      apply (one_row_iff _ _).1
      refine ⟨r, fun b hb => ?_⟩
      obtain ⟨hs, hne⟩ := Finset.mem_filter.mp hb
      exact (h b hs).resolve_right fun e => hne (e.trans hq.symm)
  · rintro (hd | hd)
    · obtain ⟨s, hs⟩ := (one_row_iff _ _).2 hd
      refine ⟨a, s, fun b hb => ?_⟩
      by_cases hp : b % p = a % p
      · exact Or.inl hp
      · exact Or.inr (hs b (Finset.mem_filter.mpr ⟨hb, hp⟩))
    · obtain ⟨r, hr⟩ := (one_row_iff _ _).2 hd
      refine ⟨r, a, fun b hb => ?_⟩
      by_cases hq : b % q = a % q
      · exact Or.inr hq
      · exact Or.inl (hr b (Finset.mem_filter.mpr ⟨hb, hq⟩))

/-- Coverage by one residue for each allowed modulus. -/
def Covered (S P : Finset ℕ) : Prop :=
  ∃ r : ℕ → ℕ, ∀ b ∈ S, ∃ p ∈ P, b % p = r p % p

/-- Exact anchor recursion. It branches over the remaining moduli, irrespective
of their sizes, and removes an entire forced residue row before recursing. -/
theorem covered_iff_anchor (S P : Finset ℕ) (a : ℕ) (ha : a ∈ S) :
    Covered S P ↔ ∃ p ∈ P, Covered (outside S p a) (P.erase p) := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨p, hp, hap⟩ := hr a ha
    refine ⟨p, hp, r, fun b hb => ?_⟩
    obtain ⟨hbs, hne⟩ := Finset.mem_filter.mp hb
    obtain ⟨q, hq, hrq⟩ := hr b hbs
    have hqp : q ≠ p := by
      rintro rfl
      exact hne (hrq.trans hap.symm)
    exact ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩, hrq⟩
  · rintro ⟨p, hp, r, hr⟩
    refine ⟨fun q => if q = p then a else r q, fun b hb => ?_⟩
    by_cases he : b % p = a % p
    · exact ⟨p, hp, by simpa using he⟩
    · obtain ⟨q, hq, heq⟩ := hr b (Finset.mem_filter.mpr ⟨hb, he⟩)
      obtain ⟨hqp, hqP⟩ := Finset.mem_erase.mp hq
      exact ⟨q, hqP, by simpa [hqp] using heq⟩

end W66.GapGcd

#print axioms W66.GapGcd.one_row_iff
#print axioms W66.GapGcd.two_rows_iff

#print axioms W66.GapGcd.covered_iff_anchor

#print axioms W66.GapGcd.two_completions_force_spacing
