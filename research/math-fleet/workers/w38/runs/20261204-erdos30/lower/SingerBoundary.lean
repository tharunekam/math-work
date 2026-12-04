import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega

/-! Lifting a modular Sidon set to the closed interval of one period allows
both endpoint representatives. Shifting the result gives a lower bound for
the same extremal cardinality used in Erdős problem 30. -/

namespace W38.SingerBoundary

/-- Two representatives in the closed interval coincide or form its endpoints. -/
theorem eq_or_endpoints {v a c : ℕ} (ha : a ≤ v) (hc : c ≤ v)
    (h : (a : ZMod v) = (c : ZMod v)) :
    a = c ∨ (a = 0 ∧ c = v) ∨ (a = v ∧ c = 0) := by
  have hm := (ZMod.natCast_eq_natCast_iff' a c v).mp h
  by_cases hav : a = v
  · subst a
    by_cases hcv : c = v
    · exact Or.inl hcv.symm
    · rw [Nat.mod_self, Nat.mod_eq_of_lt (lt_of_le_of_ne hc hcv)] at hm
      exact Or.inr (Or.inr ⟨rfl, hm.symm⟩)
  · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne ha hav)] at hm
    by_cases hcv : c = v
    · subst c
      rw [Nat.mod_self] at hm
      exact Or.inr (Or.inl ⟨hm, rfl⟩)
    · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne hc hcv)] at hm
      exact Or.inl hm

/-- The full preimage of a modular Sidon set within a closed period is Sidon. -/
theorem closed_period_isSidon {v : ℕ} {D : Set (ZMod v)} (hD : IsSidon D) :
    IsSidon {x : ℕ | x ≤ v ∧ (x : ZMod v) ∈ D} := by
  intro a ha c hc b hb d hd hsum
  obtain ⟨ha, haD⟩ := ha
  obtain ⟨hb, hbD⟩ := hb
  obtain ⟨hc, hcD⟩ := hc
  obtain ⟨hd, hdD⟩ := hd
  have hmod := congrArg (fun x : ℕ => (x : ZMod v)) hsum
  simp only [Nat.cast_add] at hmod
  rcases hD _ haD _ hcD _ hbD _ hdD hmod with h | h
  · rcases eq_or_endpoints ha hc h.1 with h' | h' | h' <;> omega
  · rcases eq_or_endpoints ha hd h.1 with h' | h' | h' <;> omega

/-- Adjoin the period to a normalized set of distinct representatives. -/
theorem adjoin_period_isSidon {v : ℕ} (A : Finset ℕ)
    (hbound : ∀ x ∈ A, x < v) (hzero : 0 ∈ A)
    (hA : IsSidon ((fun x : ℕ => (x : ZMod v)) '' (A : Set ℕ))) :
    IsSidon ((insert v A : Finset ℕ) : Set ℕ) := by
  apply Set.IsSidon.subset (closed_period_isSidon hA)
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ⟨le_rfl, ⟨0, hzero, by simp [ZMod.natCast_self]⟩⟩
  · exact ⟨(hbound x hx).le, ⟨x, hx, rfl⟩⟩

/-- Translate the augmented ruler to [1,v+1] inside the upstream extremum. -/
theorem card_add_one_le_maxSidonSubsetCard {v : ℕ} (A : Finset ℕ)
    (hbound : ∀ x ∈ A, x < v) (hzero : 0 ∈ A)
    (hA : IsSidon ((fun x : ℕ => (x : ZMod v)) '' (A : Set ℕ))) :
    A.card + 1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (v+1)) := by
  classical
  let B := insert v A
  let C := B.image Nat.succ
  have hB := adjoin_period_isSidon A hbound hzero hA
  have hC : IsSidon (C : Set ℕ) := by
    intro a ha c hc b hb d hd hs
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
    rcases hB a' ha' c' hc' b' hb' d' hd' (by omega) with h | h <;> omega
  have hsub : C ⊆ Finset.Icc 1 (v+1) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have hab : a ≤ v := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact le_rfl
      · exact (hbound a ha).le
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hvc : v ∉ A := fun hv => (Nat.lt_irrefl v) (hbound v hv)
  have hcard : C.card = A.card + 1 := by
    dsimp only [C, B]
    rw [Finset.card_image_of_injective _ Nat.succ_injective, Finset.card_insert_of_notMem hvc]
  rw [← hcard]
  unfold Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hC⟩)

end W38.SingerBoundary
