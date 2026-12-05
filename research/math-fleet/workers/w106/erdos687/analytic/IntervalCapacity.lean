import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Range
import Lean.Elab.Tactic.Omega

namespace W66.IntervalCapacity

open Finset

/-- Later survivor endpoints that can clash in the same block for at least one row.
Block numbers may depend on the prime. The chosen residues do not enter the test. -/
def collisions (S P : Finset ℕ) (block : ℕ → ℕ → ℕ) : Finset ℕ :=
  S.filter fun b => ∃ p ∈ P, ∃ a ∈ S, a < b ∧ block p a = block p b ∧ a % p = b % p

/-- For any cover by one residue per row, deleting the collision endpoints
leaves at most one survivor for each row and block. -/
theorem cover_card_le (S P : Finset ℕ) (block : ℕ → ℕ → ℕ) (bins : ℕ → Finset ℕ)
    (residue : ℕ → ℕ) (hbin : ∀ p ∈ P, ∀ b ∈ S, block p b ∈ bins p)
    (hc : ∀ b ∈ S, ∃ p ∈ P, b % p = residue p % p) :
    S.card ≤ (collisions S P block).card + ∑ p ∈ P, (bins p).card := by
  classical
  let E := collisions S P block
  let owner (b : ℕ) := if h : b ∈ S then Classical.choose (hc b h) else 0
  have ho (b : ℕ) (hb : b ∈ S) : owner b ∈ P ∧ b % owner b = residue (owner b) % owner b := by
    simpa [owner, hb] using Classical.choose_spec (hc b hb)
  let code (b : ℕ) : Σ _ : ℕ, ℕ := ⟨owner b, block (owner b) b⟩
  have hm : Set.MapsTo code ((S \ E : Finset ℕ) : Set ℕ) ((P.sigma bins : Finset _) : Set _) := by
    intro b hb
    have hs := Finset.mem_sdiff.mp hb
    exact Finset.mem_sigma.mpr ⟨(ho b hs.1).1, hbin _ (ho b hs.1).1 _ hs.1⟩
  have clash {a b p : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hp : p ∈ P)
      (hab : a < b) (hblock : block p a = block p b) (hr : a % p = b % p) :
      b ∈ E := by
    simp only [E, collisions, Finset.mem_filter]
    exact ⟨hb, p, hp, a, ha, hab, hblock, hr⟩
  have hi : Set.InjOn code ((S \ E : Finset ℕ) : Set ℕ) := by
    intro a ha b hb he
    obtain ⟨has, hae⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbs, hbe⟩ := Finset.mem_sdiff.mp hb
    have hp : owner a = owner b := congrArg Sigma.fst he
    have hblock : block (owner a) a = block (owner a) b := by
      simpa [code, ← hp] using congrArg (fun v : Σ _ : ℕ, ℕ => v.2) he
    have hr : a % owner a = b % owner a := by
      simpa [← hp] using (ho a has).2.trans (by simpa [hp] using (ho b hbs).2.symm)
    rcases lt_trichotomy a b with hab | hab | hab
    · exact False.elim (hbe (clash has hbs (ho a has).1 hab hblock hr))
    · exact hab
    · exact False.elim (hae (clash hbs has (ho a has).1 hab hblock.symm hr.symm))
  have hc' := Finset.card_le_card_of_injOn code hm hi
  have hsub : E ⊆ S := Finset.filter_subset _ _
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_sigma] at hc'
  change S.card ≤ E.card + ∑ p ∈ P, (bins p).card
  omega

/-- On a translated integer interval [start, start + H], each modulus can use a
different width. The budget pays once per occupied width block, plus only
once per colliding endpoint even when multiple moduli produce the clash. -/
theorem interval_cover_card_le (S P : Finset ℕ) (start H : ℕ) (width residue : ℕ → ℕ)
    (hs : ∀ b ∈ S, b ≤ start + H)
    (hc : ∀ b ∈ S, ∃ p ∈ P, b % p = residue p % p) :
    S.card ≤ (collisions S P (fun p b => (b - start) / width p)).card +
      ∑ p ∈ P, (H / width p + 1) := by
  let block (p b : ℕ) := (b - start) / width p
  let bins (p : ℕ) := Finset.range (H / width p + 1)
  have hbin : ∀ p ∈ P, ∀ b ∈ S, block p b ∈ bins p := by
    intro p _ b hb
    have hb' : b - start ≤ H := by have := hs b hb; omega
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hb'))
  simpa [block, bins] using cover_card_le S P block bins residue hbin hc

end W66.IntervalCapacity

#print axioms W66.IntervalCapacity.cover_card_le
#print axioms W66.IntervalCapacity.interval_cover_card_le
