import BoseEmptyWindow
import BoseFourierRuler

/-! Full-size integer Sidon rulers at squares one below prime powers. -/

namespace W38.PrimePowerEmptyArc

theorem finite_field_square_predecessor (F : Type*) [Field F] [Finite F] (p : ℕ)
    [Fact p.Prime] [CharP F p] (hq : 2 < Nat.card F) :
    Nat.card F ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((Nat.card F - 1)^2)) := by
  classical
  let E := FiniteField.Extension F p 2
  let : Fintype F := Fintype.ofFinite F
  let : Fintype E := Fintype.ofFinite E
  let q := Fintype.card F
  let M := q^2 - 1
  have hq' : 2 < q := by simpa only [q, ← Nat.card_eq_fintype_card] using hq
  have hE : Nat.card E = (Nat.card F)^2 := FiniteField.natCard_extension F p 2
  have hsiz : Fintype.card E = q^2 := by
    simpa only [q, ← Nat.card_eq_fintype_card] using hE
  have hlt : Fintype.card F < Fintype.card E := by
    rw [hsiz, pow_two]
    change q < q*q
    have hp : 0 < q := by omega
    have htwo : 1 < q := by omega
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left htwo hp
  have hout : ∃ θ : E, θ ∉ Set.range (algebraMap F E) := by
    by_contra! h
    exact (not_le_of_gt hlt) (Fintype.card_le_of_surjective _ h)
  obtain ⟨θ, hθ⟩ := hout
  have horder : Nat.card (Additive Eˣ) = M := by
    change Nat.card (Additive Eˣ) = q^2 - 1
    rw [Nat.card_eq_fintype_card, Fintype.card_additive, Fintype.card_units, hsiz]
  have hm : 0 < M := by
    change 0 < q^2-1
    have : 1 < q^2 := by nlinarith
    omega
  let : NeZero M := ⟨Nat.ne_of_gt hm⟩
  have e : ZMod M ≃+ Additive Eˣ := by
    rw [← horder]
    exact zmodAddCyclicAddEquiv (G := Additive Eˣ) inferInstance
  obtain ⟨T, hT, hc, t, hgap⟩ :=
    W38.BoseEmptyWindow.quadratic_empty_arc (F := F) (E := E) hsiz hq' rfl e θ hθ
  have harith (b : ℕ) (hb : 0 < b) :
      2*(b-1) ≤ b^2-1 ∧ b^2-1-2*(b-1) = (b-1)^2 := by
    cases b with
    | zero => omega
    | succ a =>
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, add_sq, one_pow, mul_one]
      omega
  obtain ⟨hL, hlen⟩ := harith q (by omega)
  have h := W38.SingerWindows.full_ruler_from_empty_arc T hT (2*(q-1)) hL t hgap
  change T.card ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (q^2-1-2*(q-1))) at h
  rw [hc, hlen] at h
  simpa only [Nat.card_eq_fintype_card, q] using h

theorem prime_power_square_predecessor (p k : ℕ)
    (hp : p.Prime) (hk : k ≠ 0) (hq : 2 < p^k) :
    p^k ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ((p^k-1)^2)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hcard := GaloisField.card p k hk
  have hq' : 2 < Nat.card (GaloisField p k) := by simpa only [hcard] using hq
  simpa only [hcard] using finite_field_square_predecessor (GaloisField p k) p hq'

end W38.PrimePowerEmptyArc
