import Vega13Table
import W110Whole

/-! Apply the actual 13-vertex pentagon-heavy theorem verified by W22 and W110. -/
namespace W160Vega13Fold

open W160VegaRounding W160DefectTransfer
open scoped BigOperators

theorem of_pentagon_heavy (φ : V → T) (w : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hn : (∑ x, w x) = 1) (hgood : GoodOn φ w)
    (hd : 4 < 25 * energy w)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬adj x y) → (∑ x ∈ I, w x) < 2/5)
    (hp : 0 < push φ w (.inl 4))
    (h01 : push φ w (.inr 1) ≤ push φ w (.inr 0))
    (h03 : push φ w (.inr 3) ≤ push φ w (.inr 0))
    (h34 : push φ w (.inr 4) ≤ push φ w (.inr 3))
    (hcore : 1/2 < ∑ p : Fin 5, push φ w (.inl p)) : SparseMask w := by
  have nonneg (b : T) : 0 ≤ push φ w b := by
    apply Finset.sum_nonneg
    intro x _
    split <;> first | exact hw x | rfl
  have total : (∑ b, push φ w b) = 1 := (push_total φ w).trans hn
  have ed := dominated φ w w hw (fun x => ⟨hw x, le_rfl⟩) hgood
  have density : 4 < 25 * W160RobustHalf.energy rel (push φ w) := by linarith
  have independent := push_independent φ w hw hgood hind
  obtain ⟨t,ht,hm,he⟩ := W110Vega13.pentagonHeavy (push φ w) nonneg total hp h01 h03 h34
    hcore density independent
  exact lift_mask φ w w t (fun x => ⟨hw x,le_rfl⟩) hgood ht hm he

theorem mask_of_heavy_table_entry (e : ℕ) (w : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hn : (∑ x, w x) = 1)
    (he : e ∈ Table.rows) (hc : ∀ x, 0 < w x → Table.covers e x = true)
    (hd : 4 < 25 * energy w)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬adj x y) → (∑ x ∈ I, w x) < 2/5)
    (hp : 0 < push (Table.vertex e) w (.inl 4))
    (h01 : push (Table.vertex e) w (.inr 1) ≤ push (Table.vertex e) w (.inr 0))
    (h03 : push (Table.vertex e) w (.inr 3) ≤ push (Table.vertex e) w (.inr 0))
    (h34 : push (Table.vertex e) w (.inr 4) ≤ push (Table.vertex e) w (.inr 3))
    (hcore : 1/2 < ∑ p : Fin 5, push (Table.vertex e) w (.inl p)) : SparseMask w :=
  of_pentagon_heavy (Table.vertex e) w hw hn (Table.good e w he hc) hd hind hp h01 h03 h34 hcore

end W160Vega13Fold
