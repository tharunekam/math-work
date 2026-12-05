import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Abel

namespace MathFleet.W104.AgreementBound

/-- A bound on each nonzero derivative fibre limits agreement with any additive map. -/
theorem bounded_agreement {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [DecidableEq G] [DecidableEq H] (f : G → H) (A : G →+ H)
    (S : Finset G) (D : ℕ) (hS : ∀ x ∈ S, f x = A x)
    (bound : ∀ t : G, t ≠ 0 → (Finset.univ.filter
      (fun x : G => f (x+t) - f x = A t)).card ≤ D) :
    S.card * S.card - S.card ≤ (Fintype.card G - 1) * D := by
  classical
  let diff : G × G → G := fun p => p.2 - p.1
  let dst := (Finset.univ : Finset G).erase 0
  have maps : ∀ p ∈ S.offDiag, diff p ∈ dst := by
    intro p hp
    have h := Finset.mem_offDiag.mp hp
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr h.2.2.symm, Finset.mem_univ _⟩
  have hd : dst.card = Fintype.card G - 1 := by simp [dst]
  by_contra! h
  have too : dst.card * D < S.offDiag.card := by rw [hd,Finset.offDiag_card]; exact h
  obtain ⟨t, ht, crowded⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps too
  have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
  have injbound : (S.offDiag.filter (fun p => diff p = t)).card ≤
      (Finset.univ.filter (fun x : G => f (x+t) - f x = A t)).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hpair, hdiff⟩ := Finset.mem_filter.mp hp
      obtain ⟨h₁,h₂,_⟩ := Finset.mem_offDiag.mp hpair
      have hsum : p.1 + t = p.2 := by rw [← hdiff]; dsimp [diff]; abel
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hsum,hS _ h₂,hS _ h₁,← A.map_sub,hdiff]
    · intro p hp q hq hfst
      have hp' : p.2 - p.1 = t := (Finset.mem_filter.mp hp).2
      have hq' : q.2 - q.1 = t := (Finset.mem_filter.mp hq).2
      apply Prod.ext hfst
      exact sub_right_inj.mp (by simpa only [hfst] using hp'.trans hq'.symm)
  exact (Nat.not_lt_of_ge (injbound.trans (bound t ht0))) crowded

#print axioms bounded_agreement
end MathFleet.W104.AgreementBound
