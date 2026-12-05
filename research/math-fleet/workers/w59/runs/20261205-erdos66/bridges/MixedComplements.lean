import FormalConjectures.ErdosProblems.«66»

/-! Ordered representations obtained from complementary additive sets and sparse
shifts. The exact count uses only uniqueness of each indicated pair of summands. -/

open Finset
open scoped Classical

namespace Erdos66Certificates

/-- All sums of one element from each set. -/
def pairSums (A B : Set ℕ) : Set ℕ := {n | ∃ a ∈ A, ∃ b ∈ B, a + b = n}

/-- The addition map on `A × B` is injective. -/
def pairSumDirect (A B : Set ℕ) : Prop :=
  ∀ ⦃a b a' b' : ℕ⦄, a ∈ A → b ∈ B → a' ∈ A → b' ∈ B →
    a + b = a' + b' → a = a' ∧ b = b'

/-- If `U + V` covers every natural number exactly once and the two shifted sets
are direct sums, each admissible pair of shifts contributes exactly one mixed
ordered representation. The shifts themselves may be arbitrary natural numbers. -/
theorem mixed_card_of_complements (U V D E : Set ℕ) (n : ℕ)
    (cover : ∀ k, k ∈ pairSums U V) (hUV : pairSumDirect U V)
    (hUD : pairSumDirect U D) (hVE : pairSumDirect V E) :
    ((Finset.HasAntidiagonal.antidiagonal n).filter fun p =>
      p.1 ∈ pairSums U D ∧ p.2 ∈ pairSums V E).card =
    (((Finset.range (n + 1)).product (Finset.range (n + 1))).filter fun p =>
      p.1 ∈ D ∧ p.2 ∈ E ∧ p.1 + p.2 ≤ n).card := by
  classical
  have hex (k : ℕ) : ∃ p : ℕ × ℕ, p.1 ∈ U ∧ p.2 ∈ V ∧ p.1 + p.2 = k := by
    obtain ⟨u, hu, v, hv, hs⟩ := cover k
    exact ⟨(u, v), hu, hv, hs⟩
  let base (k : ℕ) : ℕ × ℕ := Classical.choose (hex k)
  have hb (k : ℕ) : (base k).1 ∈ U ∧ (base k).2 ∈ V ∧ (base k).1 + (base k).2 = k :=
    Classical.choose_spec (hex k)
  let sparse := ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
    fun p => p.1 ∈ D ∧ p.2 ∈ E ∧ p.1 + p.2 ≤ n
  let rows := (Finset.HasAntidiagonal.antidiagonal n).filter
    fun p => p.1 ∈ pairSums U D ∧ p.2 ∈ pairSums V E
  have sparse_mem (d e : ℕ) : (d, e) ∈ sparse ↔ d ∈ D ∧ e ∈ E ∧ d + e ≤ n := by
    constructor
    · intro hp
      exact (Finset.mem_filter.mp hp).2
    · rintro ⟨hd, he, hle⟩
      have hd_lt : d < n + 1 := by omega
      have he_lt : e < n + 1 := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hd_lt, Finset.mem_range.mpr he_lt⟩, hd, he, hle⟩
  have rows_mem (x y : ℕ) : (x, y) ∈ rows ↔
      x + y = n ∧ x ∈ pairSums U D ∧ y ∈ pairSums V E := by
    simp only [rows, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
  let expand (p : ℕ × ℕ) : ℕ × ℕ :=
    ((base (n - (p.1 + p.2))).1 + p.1, (base (n - (p.1 + p.2))).2 + p.2)
  have expand_mem (p : ℕ × ℕ) (hp : p ∈ sparse) : expand p ∈ rows := by
    rcases p with ⟨d, e⟩
    obtain ⟨hd, he, hle⟩ := (sparse_mem d e).mp hp
    obtain ⟨hu, hv, hs⟩ := hb (n - (d + e))
    apply (rows_mem _ _).mpr
    exact ⟨by dsimp [expand]; omega, ⟨_, hu, d, hd, rfl⟩, ⟨_, hv, e, he, rfl⟩⟩
  let liftPair (p : ↥sparse) : ↥rows := ⟨expand p.val, expand_mem p.val p.property⟩
  have hinj : Function.Injective liftPair := by
    rintro ⟨⟨d, e⟩, hp⟩ ⟨⟨d', e'⟩, hq⟩ heq
    obtain ⟨hd, he, _⟩ := (sparse_mem d e).mp hp
    obtain ⟨hd', he', _⟩ := (sparse_mem d' e').mp hq
    obtain ⟨hu, hv, _⟩ := hb (n - (d + e))
    obtain ⟨hu', hv', _⟩ := hb (n - (d' + e'))
    have hx := congrArg (fun z : ↥rows => z.val.1) heq
    have hy := congrArg (fun z : ↥rows => z.val.2) heq
    have hdd := (hUD hu hd hu' hd' hx).2
    have hee := (hVE hv he hv' he' hy).2
    exact Subtype.ext (Prod.ext hdd hee)
  have hsurj : Function.Surjective liftPair := by
    rintro ⟨⟨x, y⟩, hrow⟩
    obtain ⟨hs, ⟨u, hu, d, hd, hx⟩, ⟨v, hv, e, he, hy⟩⟩ := (rows_mem x y).mp hrow
    have hle : d + e ≤ n := by omega
    obtain ⟨hu', hv', hs'⟩ := hb (n - (d + e))
    obtain ⟨hu_eq, hv_eq⟩ := hUV hu' hv' hu hv (by omega)
    refine ⟨⟨(d, e), (sparse_mem d e).mpr ⟨hd, he, hle⟩⟩, ?_⟩
    apply Subtype.ext
    change ((base (n - (d + e))).1 + d, (base (n - (d + e))).2 + e) = (x, y)
    exact Prod.ext (by simpa only [hu_eq] using hx) (by simpa only [hv_eq] using hy)
  have hcard := Fintype.card_congr (Equiv.ofBijective liftPair ⟨hinj, hsurj⟩)
  change rows.card = sparse.card
  simpa only [Fintype.card_coe] using hcard.symm

end Erdos66Certificates

#print axioms Erdos66Certificates.mixed_card_of_complements
