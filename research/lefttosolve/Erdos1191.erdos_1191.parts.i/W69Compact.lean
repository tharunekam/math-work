import FormalConjectures.ErdosProblems.«1191»
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite

/-! # Finite obstructions for growth on a prescribed grid of ranks -/

namespace W69Compact

open Filter Set

/-- A bounded tuple of the first `r H + 1` marks. All quantifiers range over finite types. -/
def Prefix (r c : ℕ → ℕ) (H : ℕ) : Prop :=
  ∃ p : Fin (r H + 1) → Fin (c H + 1),
    (∀ i j, i < j → (p i).val < (p j).val) ∧
    (∀ i j s t, (p i).val + (p s).val = (p j).val + (p t).val →
      ((p i).val = (p j).val ∧ (p s).val = (p t).val) ∨
      ((p i).val = (p t).val ∧ (p s).val = (p j).val)) ∧
    ∀ (k : Fin (H + 1)) i, i.val = r k.val → (p i).val ≤ c k.val

instance (r c : ℕ → ℕ) (H : ℕ) : Decidable (Prefix r c H) := by
  unfold Prefix
  infer_instance

/-- Compatible choices in an infinite sequence exist if each finite horizon has
some valid tuple. The tuples supplied at different horizons may be unrelated. -/
theorem exists_sequence_iff_all_prefixes (r c : ℕ → ℕ) (hr : Monotone r)
    (hgrid : ∀ i, i ≤ r i) :
    (∃ a : ℕ → ℕ, StrictMono a ∧ IsSidon (range a) ∧ ∀ k, a (r k) ≤ c k) ↔
      ∀ H, Prefix r c H := by
  constructor
  · rintro ⟨a, ha, hsid, hcap⟩ H
    let p : Fin (r H + 1) → Fin (c H + 1) := fun i =>
      ⟨a i.val, Nat.lt_succ_of_le ((ha.monotone (Nat.le_of_lt_succ i.isLt)).trans (hcap H))⟩
    refine ⟨p, fun i j hij => ha hij, ?_, ?_⟩
    · intro i j s t h
      exact hsid _ ⟨i.val, rfl⟩ _ ⟨j.val, rfl⟩ _ ⟨s.val, rfl⟩ _ ⟨t.val, rfl⟩ h
    · intro k i hi
      change a i.val ≤ c k.val
      rw [hi]
      exact hcap _
  · intro hpre
    classical
    choose p hp using hpre
    let W (H i : ℕ) : ℕ :=
      if hi : i ≤ r H then (p H ⟨i, Nat.lt_succ_of_le hi⟩).val else 0
    have eval (H i : ℕ) (hi : i ≤ r H) :
        W H i = (p H ⟨i, Nat.lt_succ_of_le hi⟩).val := dif_pos hi
    have incr (H i j : ℕ) (hij : i < j) (hj : j ≤ r H) : W H i < W H j := by
      rw [eval H i (hij.le.trans hj), eval H j hj]
      exact (hp H).1 _ _ hij
    have cap (H k : ℕ) (hk : k ≤ H) : W H (r k) ≤ c k := by
      rw [eval H (r k) (hr hk)]
      exact (hp H).2.2 ⟨k, Nat.lt_succ_of_le hk⟩ _ rfl
    let U := hyperfilter ℕ
    have large (i : ℕ) : ∀ᶠ H in (U : Filter ℕ), i ≤ H :=
      Nat.hyperfilter_le_atTop (eventually_ge_atTop i)
    have bounded (i : ℕ) : ∀ᶠ H in (U : Filter ℕ), W H i ≤ c i := by
      filter_upwards [large i] with H hi
      rcases (hgrid i).lt_or_eq with h | h
      · exact (incr H i (r i) h (hr hi)).le.trans (cap H i hi)
      · calc
          W H i = W H (r i) := congrArg (W H) h
          _ ≤ c i := cap H i hi
    have stationary (i : ℕ) : ∃ n : ℕ, ∀ᶠ H in (U : Filter ℕ), W H i = n := by
      have hfin : ∀ᶠ H in (U : Filter ℕ), ∃ n ∈ Set.Iic (c i), W H i = n :=
        (bounded i).mono fun H h => ⟨W H i, h, rfl⟩
      obtain ⟨n, _, hn⟩ := (Ultrafilter.eventually_exists_mem_iff
        (f := U) (Set.finite_Iic (c i))).mp hfin
      exact ⟨n, hn⟩
    choose a ha using stationary
    have agree (M : ℕ) : ∃ H, M ≤ H ∧ ∀ i ≤ M, W H i = a i := by
      have h : ∀ᶠ H in (U : Filter ℕ), ∀ i ∈ Finset.range (M + 1), W H i = a i :=
        (eventually_all_finset _).2 fun i _ => ha i
      obtain ⟨H, hH, hh⟩ := ((large M).and h).exists
      exact ⟨H, hH, fun i hi => hh i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
    refine ⟨a, ?_, ?_, ?_⟩
    · intro i j hij
      obtain ⟨H, hH, hh⟩ := agree j
      rw [← hh i hij.le, ← hh j le_rfl]
      exact incr H i j hij (hH.trans (hgrid H))
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hsum
      let M := i + j + s + t
      obtain ⟨H, hH, hh⟩ := agree M
      have hMr : M ≤ r H := hH.trans (hgrid H)
      have point (z : ℕ) (hz : z ≤ M) :
          (p H ⟨z, Nat.lt_succ_of_le (hz.trans hMr)⟩).val = a z :=
        (eval H z (hz.trans hMr)).symm.trans (hh z hz)
      have hi := point i (by dsimp [M]; omega)
      have hj := point j (by dsimp [M]; omega)
      have hs := point s (by dsimp [M]; omega)
      have ht := point t (by dsimp [M]; omega)
      rw [← hi, ← hj, ← hs, ← ht] at hsum ⊢
      exact (hp H).2.1 _ _ _ _ hsum
    · intro k
      obtain ⟨H, hH, hh⟩ := agree (r k)
      rw [← hh (r k) le_rfl]
      exact cap H k ((hgrid k).trans hH)

/-- Absence of an infinite capped Sidon sequence has a finite, decidable obstruction. -/
theorem no_sequence_iff_finite_obstruction (r c : ℕ → ℕ) (hr : Monotone r)
    (hgrid : ∀ i, i ≤ r i) :
    (¬ ∃ a : ℕ → ℕ, StrictMono a ∧ IsSidon (range a) ∧ ∀ k, a (r k) ≤ c k) ↔
      ∃ H, ¬ Prefix r c H := by
  classical
  rw [exists_sequence_iff_all_prefixes r c hr hgrid, not_forall]

end W69Compact
