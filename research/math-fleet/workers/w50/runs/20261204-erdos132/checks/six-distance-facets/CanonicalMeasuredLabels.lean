import CanonicalListCounts

namespace Erdos132.SixColourFacets

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

private theorem count_observed {α : Type} (es : List α) (mark : α → Nat) (c : Nat)
    (obs : α → Bool) (agree : ∀ e ∈ es, mark e = c ↔ obs e = true) :
    (es.map mark).count c = (es.filter obs).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have head := agree e (by simp)
    have tail := ih (fun a ha => agree a (List.mem_cons_of_mem _ ha))
    by_cases hit : mark e = c
    · simp [List.count_cons,hit,head.mp hit,tail]
    · have no : obs e = false := by
        cases he : obs e with
        | false => rfl
        | true => exact False.elim (hit (head.mpr he))
      simp [List.count_cons,hit,Ne.symm hit,no,tail]

/-- A genuinely measured finite colour labelling, in any ordering of the
sites, recovers the occurrence count of every label including absent ones. -/
theorem canonical_label_frequency (A : Finset EuclideanPlane)
    (vs : List EuclideanPlane) (unique : vs.Nodup) (same : ∀ x, x ∈ vs ↔ x ∈ A)
    (label : EuclideanPlane × EuclideanPlane → Nat) (value : Nat → ℝ) (k : Nat)
    (bounded : ∀ e ∈ upperPairs vs, label e < k)
    (separate : ∀ a < k, ∀ b < k, value a = value b → a = b)
    (measures : ∀ e ∈ upperPairs vs, edgeDistance e = value (label e))
    (c : Nat) (hc : c < k) :
    ((upperPairs vs).map label).count c = pairMultiplicity A (value c) := by
  classical
  rw [← measured_eq_multiplicity A vs unique same]
  apply count_observed
  intro e he
  simp only [decide_eq_true_eq]
  rw [measures e he]
  exact ⟨congrArg value, separate (label e) (bounded e he) c hc⟩

theorem realized_of_positive_frequency (A : Finset EuclideanPlane) (d : ℝ)
    (pos : 0 < pairMultiplicity A d) : d ∈ A.offDiag.image (fun e => dist e.1 e.2) := by
  classical
  let directed := A.offDiag.filter (fun p => dist p.1 p.2=d)
  change 0 < directed.card / 2 at pos
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < directed.card by omega)
  obtain ⟨diag,eq⟩ := mem_filter.mp he
  exact mem_image.mpr ⟨e,diag,eq⟩

/-- Distinct measured labels with positive count at most the number of sites
inject directly into the upstream rare-distance finset. -/
theorem canonical_rare_lower_of_labels (A : Finset EuclideanPlane)
    (vs : List EuclideanPlane) (unique : vs.Nodup) (same : ∀ x, x ∈ vs ↔ x ∈ A)
    (label : EuclideanPlane × EuclideanPlane → Nat) (value : Nat → ℝ) (k : Nat)
    (bounded : ∀ e ∈ upperPairs vs, label e < k)
    (separate : ∀ a < k, ∀ b < k, value a = value b → a = b)
    (measures : ∀ e ∈ upperPairs vs, edgeDistance e = value (label e)) :
    (((List.range k).filter (fun c => decide
      (0 < ((upperPairs vs).map label).count c ∧ ((upperPairs vs).map label).count c ≤ A.card))).length)
      ≤ (rareDistances A).card := by
  classical
  let freq := fun c => ((upperPairs vs).map label).count c
  let indices := (List.range k).filter (fun c => decide (0 < freq c ∧ freq c ≤ A.card))
  have nodup : indices.Nodup := by apply List.Nodup.filter; exact List.nodup_range
  change indices.length ≤ (rareDistances A).card
  rw [← List.toFinset_card_of_nodup nodup]
  have decode (c : Nat) (hc : c ∈ indices.toFinset) : c < k ∧ 0 < freq c ∧ freq c ≤ A.card := by
    simpa [indices] using hc
  apply card_le_card_of_injOn value
  · intro c hc
    obtain ⟨lt,pos,small⟩ := decode c hc
    have eq := canonical_label_frequency A vs unique same label value k bounded separate measures c lt
    change freq c = pairMultiplicity A (value c) at eq
    rw [eq] at pos small
    exact mem_filter.mpr ⟨realized_of_positive_frequency A (value c) pos,pos,small⟩
  · intro a ha b hb eq
    exact separate a (decode a ha).1 b (decode b hb).1 eq

end Erdos132.SixColourFacets

#print axioms Erdos132.SixColourFacets.canonical_label_frequency
#print axioms Erdos132.SixColourFacets.canonical_rare_lower_of_labels
