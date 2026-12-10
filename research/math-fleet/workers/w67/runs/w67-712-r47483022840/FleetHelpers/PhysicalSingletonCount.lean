import FleetHelpers.PhysicalTypePatternCount
import Mathlib.Tactic.Ring

/-! Exact inclusion-exclusion for two repeated fibres with a singleton.
The forbidden choices at each root depend on the chosen singleton.
This counts the full physical code set, not a projected density.
Candidate source: official compilation and axiom replay pending. -/

namespace FleetHelpers.PhysicalMultiplicityLink

open Finset

variable {A B Z : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq Z]

/-- Choose a singleton and both fibre choices that avoid its types. -/
def singletonCodes (S : Finset Z) (P : Finset A) (Q : Finset B)
    (X : Z → Finset A) (Y : Z → Finset B) :
    Finset (Σ _ : Z, A × B) :=
  S.sigma fun z => (P \ X z).product (Q \ Y z)

/-- Inclusion-exclusion for independently chosen fibre codes, with no
subtraction in the final natural-number identity. -/
theorem singleton_choice_balance (P X : Finset A) (Q Y : Finset B)
    (hx : X ⊆ P) (hy : Y ⊆ Q) :
    ((P \ X).product (Q \ Y)).card + X.card * Q.card + P.card * Y.card =
      P.card * Q.card + X.card * Y.card := by
  have hp : (P \ X).card + X.card = P.card := by
    simpa only [inter_eq_right.mpr hx] using card_sdiff_add_card_inter P X
  have hq : (Q \ Y).card + Y.card = Q.card := by
    simpa only [inter_eq_right.mpr hy] using card_sdiff_add_card_inter Q Y
  change ((P \ X) ×ˢ (Q \ Y)).card + X.card * Q.card + P.card * Y.card =
    P.card * Q.card + X.card * Y.card
  rw [card_product, ← hp, ← hq]
  ring

omit [DecidableEq Z] in
/-- Aggregate the correction for the overlap of both forbidden sets. -/
theorem singleton_codes_balance (S : Finset Z) (P : Finset A) (Q : Finset B)
    (X : Z → Finset A) (Y : Z → Finset B)
    (hx : ∀ z ∈ S, X z ⊆ P) (hy : ∀ z ∈ S, Y z ⊆ Q) :
    (singletonCodes S P Q X Y).card +
      (∑ z ∈ S, (X z).card * Q.card) +
      (∑ z ∈ S, P.card * (Y z).card) =
      S.card * (P.card * Q.card) + ∑ z ∈ S, (X z).card * (Y z).card := by
  classical
  have h := sum_congr (s₁ := S) (s₂ := S) rfl
    (fun z hz => singleton_choice_balance P (X z) Q (Y z) (hx z hz) (hy z hz))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at h
  simpa [singletonCodes, card_sigma] using h

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

omit [Fintype V] in
/-- For a fixed repeated pair and a unique singleton colour different
from both roots, a physical union recovers its first fibre. -/
theorem recover_insert_left (f : V → W) (i j : W) (z : V)
    (P Q : Finset V) (ij : i ≠ j) (zi : f z ≠ i)
    (hp : ∀ v ∈ P, f v = i) (hq : ∀ v ∈ Q, f v = j) :
    (insert z (P ∪ Q)).filter (fun v => f v = i) = P := by
  classical
  have eq : insert z (P ∪ Q) = P ∪ insert z Q := by
    ext v
    simp only [mem_insert, mem_union]
    tauto
  rw [eq]
  apply recover_union_fibre f i P (insert z Q) hp
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · exact zi
  · intro h
    exact ij (h.symm.trans (hq v hv))

omit [Fintype V] in
/-- The companion singleton is also recovered once both fibres are known. -/
theorem recover_insert_singleton (f : V → W) (i j : W) (z : V)
    (P Q : Finset V) (zi : f z ≠ i) (zj : f z ≠ j)
    (hp : ∀ v ∈ P, f v = i) (hq : ∀ v ∈ Q, f v = j) :
    (insert z (P ∪ Q)).filter (fun v => f v ≠ i ∧ f v ≠ j) = {z} := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨hm, hn, hn'⟩ := mem_filter.mp hv
    rcases mem_insert.mp hm with rfl | hm
    · exact mem_singleton_self _
    · rcases mem_union.mp hm with h | h
      · exact (hn (hp v h)).elim
      · exact (hn' (hq v h)).elim
  · intro hv
    have eq := mem_singleton.mp hv
    subst v
    exact mem_filter.mpr ⟨mem_insert_self _ _, zi, zj⟩

end FleetHelpers.PhysicalMultiplicityLink
