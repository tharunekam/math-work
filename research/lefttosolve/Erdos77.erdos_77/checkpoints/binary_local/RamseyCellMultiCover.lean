import RamseyCellAtomCritical
import Mathlib.Data.Fintype.BigOperators

namespace Erdos77CellRules

open Finset Erdos77Rules

/-- Counting a cell set by its second coordinate, including empty fibers. -/
private theorem card_as_columns {N : ℕ} (S : Finset (Fin N × Fin N)) :
    S.card = ∑ w : Fin N, (univ.filter (fun v : Fin N => (v,w) ∈ S)).card := by
  classical
  calc
    S.card = ∑ w : Fin N, (S.filter (fun x => x.2 = w)).card := by
      apply card_eq_sum_card_fiberwise (f := Prod.snd)
      intro x _
      exact mem_univ (Prod.snd x)
    _ = _ := by
      apply sum_congr rfl
      intro w _
      apply card_bij (fun x _ => x.1)
      · rintro ⟨v,u⟩ hx
        obtain ⟨hs, eq⟩ := mem_filter.mp hx
        change u = w at eq
        subst u
        exact mem_filter.mpr ⟨mem_univ _, hs⟩
      · rintro ⟨v,u⟩ hv ⟨z,t⟩ hz eq
        exact Prod.ext eq ((mem_filter.mp hv).2.trans (mem_filter.mp hz).2.symm)
      · intro v hv
        exact ⟨(v,w), mem_filter.mpr ⟨(mem_filter.mp hv).2, rfl⟩, rfl⟩

/-- A two-factor Boolean rule may be chosen separately for each agreement
set, and all pairs of distinct cells outside the set are unrestricted. -/
theorem agreement_set_small {N k : ℕ} (big : 2^40 ≤ k) (order : N = SimpleGraph.diagonalRamsey k-1)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (K : Color (Fin N × Fin N)) (S : Finset (Fin N × Fin N)) (rule : Bool → Bool → Bool)
    (agree : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → K x y = gridRule (colorOf G) (colorOf H) rule x y)
    (avoid : ∀ c, ¬ ∃ e : Fin (2*k) ↪ Fin N × Fin N, mono K c e) :
    2^(k/200) * S.card < N*N := by
  classical
  let lab (x : Fin N × Fin N) := decide (x ∈ S)
  have h := critical_atom_small big order G H gr gb hr hb lab true rule K
    (fun x y hx hy ne => agree x (of_decide_eq_true hx) y (of_decide_eq_true hy) ne) avoid
  simpa only [lab, decide_eq_true_eq, ← card_as_columns S] using h

/-- An integer multi-cover may contain overlapping sets, repeat them with
multiplicity, and leave their pairwise rules unrelated. The integer gap at
each set gives a rational fractional-cover bound after clearing denominators. -/
theorem multicover_bound {U I : Type*} [Fintype U] [DecidableEq U] [Fintype I]
    (S : I → Finset U) (w : I → ℕ) (L d : ℕ)
    (cover : ∀ x, d ≤ ∑ i, if x ∈ S i then w i else 0)
    (cap : ∀ i, L * (S i).card < Fintype.card U) :
    L * (Fintype.card U * d) ≤ (Fintype.card U-1) * ∑ i, w i := by
  classical
  have count (i : I) : (∑ x : U, if x ∈ S i then w i else 0) = (S i).card * w i := by
    rw [← sum_filter]
    simp
  have lower : Fintype.card U * d ≤ ∑ i, (S i).card * w i := by
    calc
      _ = ∑ _x : U, d := by simp
      _ ≤ ∑ x : U, ∑ i, if x ∈ S i then w i else 0 :=
        sum_le_sum (fun x _ => cover x)
      _ = _ := by rw [sum_comm]; simp_rw [count]
  calc
    _ ≤ L * ∑ i, (S i).card * w i := Nat.mul_le_mul_left _ lower
    _ = ∑ i, (L * (S i).card) * w i := by simp only [mul_sum, Nat.mul_assoc]
    _ ≤ ∑ i, (Fintype.card U-1) * w i :=
      sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (cap i)))
    _ = _ := (mul_sum _ _ _).symm

/-- A positive rational multi-cover of an actual critical grid needs
total weight strictly larger than the exponential threshold, even when
different agreement sets overlap and use different Boolean tables. -/
theorem critical_agreement_multicover {N k : ℕ} (big : 2^40 ≤ k)
    (order : N = SimpleGraph.diagonalRamsey k-1) (G H : SimpleGraph (Fin N))
    (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k) (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (K : Color (Fin N × Fin N)) (avoid : ∀ c, ¬ ∃ e : Fin (2*k) ↪ Fin N × Fin N, mono K c e)
    {I : Type*} [Fintype I] (S : I → Finset (Fin N × Fin N)) (w : I → ℕ) (d : ℕ)
    (rule : I → Bool → Bool → Bool)
    (agree : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → K x y = gridRule (colorOf G) (colorOf H) (rule i) x y)
    (cover : ∀ x, d ≤ ∑ i, if x ∈ S i then w i else 0) :
    2^(k/200) * (N*N*d) ≤ (N*N-1) * ∑ i, w i := by
  have bounds (i : I) := agreement_set_small big order G H gr gb hr hb K (S i) (rule i) (agree i) avoid
  have h := multicover_bound S w (2^(k/200)) d cover
    (fun i => by simpa only [Fintype.card_prod, Fintype.card_fin] using bounds i)
  simpa only [Fintype.card_prod, Fintype.card_fin] using h

end Erdos77CellRules

#print axioms Erdos77CellRules.agreement_set_small
#print axioms Erdos77CellRules.multicover_bound
#print axioms Erdos77CellRules.critical_agreement_multicover
